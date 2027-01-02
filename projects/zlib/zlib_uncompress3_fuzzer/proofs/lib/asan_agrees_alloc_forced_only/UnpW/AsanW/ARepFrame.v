(* reloc-zl14c fbd7b4ab3f8be3ca2f155fe97a4d041a *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr ITree Nodes Decode Tac InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.AImg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ABase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ABytes OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ACanary OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AModelFacts OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ARep OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ALayout OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.AHeapP OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ARepKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ARepFrame () := KReplay.lz_vm "##HuC:9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5AsanW4ARep7arep_rtI47Corelib5Lists7ListDef6Forall00!sG,4Init9Datatypes4prod!sF/7Numbers7BinNums1Z00C9!u?s3Lib5Frame=disjoint_fromC!tv;3fst!sC=sndC<!w3~9ARep!t}$7CANSEC26!s4$s8rt_hullsC46Std!wG+4List:!wD%_invK!wFA1K!wF?2!sD=8positive!sKI1!sKG3!t{=list02!{>~nW5ABase5ATP88!t7~!t7'4ATSDC5!x'&6ZArith6BinInt1Z3add!tS~!tS'6al_ctx!w>B1!yz7?!yz,_tail!~G25Logic3and!}|{4Step8rw_cells!#5I~W4AImg5asegsI!#4@xCells4cell00K!t1~!t1%1C45stdpp9bitvector;definitions7Z_to_bv!~z>N02!zz=pow!u:~!u:&3!t1~!t1&4!t1~!t1&2!#6~?1!#46~!#46&al_tK!}s<!tQ~!#:}/;!}|$_frame!yp<6of_natC!w]~:!tV%size!#A|~!#A|$8!#A|%3!#?&~!#?&<9rt3!#?'$!#7c72ex!#CF>list00I!#3P?2bv!#4~~!#4~&5!#:_;3nat!|s/!sE7!{I~anW7ACanaryApremap_c!s4$_any".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Lemma get_cls_put_cls_eq : forall c r st, get_cls (put_cls c r st) c = r.
Proof. intros. unfold get_cls, put_cls, set_cls. cbn. rewrite lookup_insert_eq. reflexivity. Qed.
Lemma get_cls_put_cls_ne : forall c c' r st, c' <> c -> get_cls (put_cls c r st) c' = get_cls st c'.
Proof. intros. unfold get_cls, put_cls, set_cls. cbn. rewrite lookup_insert_ne by congruence. reflexivity. Qed.
Lemma get_cls_set_next : forall v st c, get_cls (set_next v st) c = get_cls st c. Proof. reflexivity. Qed.
Lemma get_cls_set_live : forall v st c, get_cls (set_live v st) c = get_cls st c. Proof. reflexivity. Qed.
Lemma max_count_eq : forall st st' c, a_cinit st' = a_cinit st -> max_count st' c = max_count st c.
Proof. intros st st' c E. unfold max_count. rewrite E. reflexivity. Qed.

(* [comment removed for export] *)
Definition st_fast (st : astate) (c n cnt : Z) : astate :=
  set_next (N.succ (a_next st)) (set_live (<[ a_next st := CPrim c n ]> (a_live st))
    (put_cls c (cls_set_count (cnt - 1) (get_cls st c)) st)).

Lemma st_fast_fields : forall st c n cnt,
     a_space_beg (st_fast st c n cnt) = a_space_beg st /\ a_ptr_array (st_fast st c n cnt) = a_ptr_array st
  /\ a_nres (st_fast st c n cnt) = a_nres st /\ a_nsec (st_fast st c n cnt) = a_nsec st
  /\ a_cinit (st_fast st c n cnt) = a_cinit st
  /\ a_live (st_fast st c n cnt) = <[ a_next st := CPrim c n ]> (a_live st)
  /\ a_next (st_fast st c n cnt) = N.succ (a_next st)
  /\ a_qloc (st_fast st c n cnt) = a_qloc st /\ a_qloc_bytes (st_fast st c n cnt) = a_qloc_bytes st
  /\ a_qglob (st_fast st c n cnt) = a_qglob st /\ a_qglob_bytes (st_fast st c n cnt) = a_qglob_bytes st.
Proof. intros. repeat split; reflexivity. Qed.

Lemma st_fast_cls : forall st c n cnt c',
  get_cls (st_fast st c n cnt) c' = if c' =? c then cls_set_count (cnt - 1) (get_cls st c) else get_cls st c'.
Proof.
  intros. unfold st_fast. rewrite get_cls_set_next, get_cls_set_live.
  destruct (Z.eqb_spec c' c) as [->|NE]; [apply get_cls_put_cls_eq | apply get_cls_put_cls_ne; exact NE].
Qed.

Lemma st_fast_counters : forall st c n cnt c',
     c_mapped_user (get_cls (st_fast st c n cnt) c') = c_mapped_user (get_cls st c')
  /\ c_allocated_user (get_cls (st_fast st c n cnt) c') = c_allocated_user (get_cls st c')
  /\ c_num_freed (get_cls (st_fast st c n cnt) c') = c_num_freed (get_cls st c')
  /\ c_mapped_free_array (get_cls (st_fast st c n cnt) c') = c_mapped_free_array (get_cls st c')
  /\ c_count (get_cls (st_fast st c n cnt) c') = (if c' =? c then cnt - 1 else c_count (get_cls st c')).
Proof. intros. rewrite st_fast_cls. destruct (Z.eqb_spec c' c) as [->|NE]; repeat split; reflexivity. Qed.

Lemma st_fast_max_count : forall st c n cnt c', max_count (st_fast st c n cnt) c' = max_count st c'.
Proof. intros. apply max_count_eq. reflexivity. Qed.
Lemma st_fast_ndist : forall st c n cnt c', ndist (st_fast st c n cnt) c' = ndist st c'.
Proof. intros. unfold ndist. rewrite (proj1 (proj2 (st_fast_counters st c n cnt c'))). reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma size_of_class_facts : forall c, 1 <= c < K_NUM_CLASSES ->
  16 <= size_of_class c <= 65536 /\ size_of_class c mod 16 = 0.
Proof.
  intros c Hc. unfold K_NUM_CLASSES in Hc.
  enough (B : (16 <=? size_of_class c) && (size_of_class c <=? 65536) && (size_of_class c mod 16 =? 0) = true).
  { apply andb_prop in B. destruct B as [B B3]. apply andb_prop in B. destruct B as [B1 B2].
    apply Z.leb_le in B1. apply Z.leb_le in B2. apply Z.eqb_eq in B3. lia. }
  assert (E : exists i, (0 <= i < 31)%nat /\ c = Z.of_nat i + 1).
  { exists (Z.to_nat (c - 1)). split; lia. }
  destruct E as (i & Hi & ->).
  do 31 (destruct i as [|i]; [vm_compute; reflexivity|]). lia.
Qed.

Lemma shlen_div : forall d, shlen d = d / 8.
Proof. intros. unfold shlen. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.
Lemma shad_div : forall a, shad a = a / 8 + ASHOFF.
Proof. intros. unfold shad. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. lia. Qed.
Lemma shad_add : forall a d, a mod 8 = 0 -> shad (a + d) = shad a + d / 8.
Proof. intros a d H. rewrite !shad_div. Z.div_mod_to_equations. lia. Qed.
Lemma shad_add_shlen : forall a d, a mod 8 = 0 -> shad (a + d) = shad a + shlen d.
Proof. intros. rewrite shlen_div. apply shad_add. assumption. Qed.
(* [comment removed for export] *)
Lemma shad_sep : forall a1 n1 a2, a1 + n1 <= a2 -> a1 mod 8 = 0 -> shad a1 + shlen n1 <= shad a2.
Proof. intros a1 n1 a2 H M. rewrite !shad_div, shlen_div. Z.div_mod_to_equations. lia. Qed.
Lemma shlen_mono : forall a b, a <= b -> shlen a <= shlen b.
Proof. intros. rewrite !shlen_div. apply Z.div_le_mono; lia. Qed.
Lemma shlen_nonneg : forall a, 0 <= a -> 0 <= shlen a.
Proof. intros. rewrite shlen_div. apply Z.div_pos; lia. Qed.
Lemma shlen_mul8 : forall q, shlen (8 * q) = q.
Proof. intros. rewrite shlen_div. rewrite Z.mul_comm, Z.div_mul by lia. reflexivity. Qed.
Lemma granules_eq : forall n, 0 <= n -> granules n = shlen (n - n mod 8) + (if n mod 8 =? 0 then 0 else 1).
Proof. intros n H. unfold granules. rewrite !shlen_div. destruct (Z.eqb_spec (n mod 8) 0); Z.div_mod_to_equations; lia. Qed.
Lemma shlen_floor : forall n, shlen (n - n mod 8) = shlen n.
Proof. intros n. rewrite !shlen_div. Z.div_mod_to_equations. lia. Qed.

Lemma aregion_mod : forall L c, al_space_beg L mod K_ALIGN = 0 -> aregion L c mod 65536 = 0.
Proof. intros L c H. unfold aregion, K_REGION, K_ALIGN in *. change (2^32) with (65536 * 65536). Z.div_mod_to_equations. lia. Qed.

Lemma regions_sep : forall L c1 c2, c1 < c2 -> aregion L c1 + K_REGION <= aregion L c2.
Proof. intros L c1 c2 H. unfold aregion, K_REGION. nia. Qed.

Lemma slots_sep : forall L c k1 k2, 0 <= k1 -> k1 < k2 -> 0 <= size_of_class c ->
  aslot_addr L c k1 + size_of_class c <= aslot_addr L c k2.
Proof. intros L c k1 k2 H1 H2 HS. unfold aslot_addr. nia. Qed.

Lemma slots_disjoint : forall L c k1 k2, 0 <= k1 -> 0 <= k2 -> k1 <> k2 -> 0 <= size_of_class c ->
  aslot_addr L c k1 + size_of_class c <= aslot_addr L c k2 \/ aslot_addr L c k2 + size_of_class c <= aslot_addr L c k1.
Proof.
  intros L c k1 k2 H1 H2 NE HS. destruct (Z.lt_ge_cases k1 k2).
  - left. apply slots_sep; lia.
  - right. apply slots_sep; lia.
Qed.

(* [comment removed for export] *)
Lemma slot_in_region : forall L st c k, let r := get_cls st c in let S := size_of_class c in
  0 < S -> 0 <= c_allocated_user r -> 0 <= k < ndist st c ->
  aregion L c <= aslot_addr L c k /\ aslot_addr L c k + S <= aregion L c + c_allocated_user r /\ 0 <= k * S.
Proof.
  intros L st c k r S HS HA HK. unfold ndist in HK. subst r S. unfold aslot_addr.
  set (A := c_allocated_user (get_cls st c)) in *. set (S := size_of_class c) in *.
  assert (P0 : 0 <= k * S) by (apply Z.mul_nonneg_nonneg; lia).
  assert (M1 : (k + 1) * S <= A / S * S) by (apply Z.mul_le_mono_nonneg_r; lia).
  pose proof (Z.mul_div_le A S ltac:(lia)) as M2. rewrite Z.mul_comm in M2.
  split; [lia|]. split; [| exact P0]. rewrite Z.mul_add_distr_r, Z.mul_1_l in M1. lia.
Qed.

Lemma slot_aligned : forall L c k, al_space_beg L mod K_ALIGN = 0 -> 1 <= c < K_NUM_CLASSES ->
  aslot_addr L c k mod 16 = 0.
Proof.
  intros L c k H Hc. pose proof (size_of_class_facts c Hc) as [_ M]. pose proof (aregion_mod L c H) as R.
  unfold aslot_addr. set (S := size_of_class c) in *. set (R0 := aregion L c) in *.
  replace (k * S) with ((k * (S / 16)) * 16) by (Z.div_mod_to_equations; nia).
  rewrite Z.add_mod, Z_mod_mult, Z.add_0_r, Z.mod_mod by lia. Z.div_mod_to_equations. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition xcons (b : xbusy) (upd : Z -> xclass -> xclass) (X : aconc) : aconc :=
  mkAConc (fun c => if c =? xb_class b then upd c (x_cls X c) else x_cls X c) (b :: x_busy X).

Lemma busy_of_cons : forall b bs X c k,
  busy_of (mkAConc X (b :: bs)) c k =
    if (xb_class b =? c) && (xb_slot b =? k) then Some b else busy_of (mkAConc X bs) c k.
Proof. intros. unfold busy_of. cbn. destruct ((xb_class b =? c) && (xb_slot b =? k)); reflexivity. Qed.

Lemma busy_slots_cons : forall b bs X c,
  busy_slots (mkAConc X (b :: bs)) c = (if xb_class b =? c then [xb_slot b] else []) ++ busy_slots (mkAConc X bs) c.
Proof. intros. unfold busy_slots. cbn. destruct (xb_class b =? c); reflexivity. Qed.

Lemma busy_of_x_cls : forall X X' bs c k, busy_of (mkAConc X bs) c k = busy_of (mkAConc X' bs) c k.
Proof. reflexivity. Qed.
Lemma busy_slots_x_cls : forall X X' bs c, busy_slots (mkAConc X bs) c = busy_slots (mkAConc X' bs) c.
Proof. reflexivity. Qed.

(* [comment removed for export] *)
Lemma cache_split_last : forall (l : list Z) k,
  nth_error l (length l - 1) = Some k -> l = removelast l ++ [k].
Proof.
  intros l k H. destruct l as [|a l'] eqn:E; [cbn in H; discriminate|]. rewrite <- E in *.
  assert (NE : l <> []) by (subst; discriminate).
  rewrite (app_removelast_last k NE) at 1. f_equal. f_equal.
  rewrite (app_removelast_last k NE) in H.
  rewrite length_app in H. cbn [length] in H. rewrite nth_error_app2 in H by lia.
  replace (length (removelast l) + 1 - 1 - length (removelast l))%nat with 0%nat in H by lia. cbn in H. congruence.
Qed.

Lemma length_removelast : forall {A} (l : list A), l <> [] -> length (removelast l) = (length l - 1)%nat.
Proof.
  intros A l NE. induction l as [|a l IH]; [congruence|]. destruct l as [|b l'].
  - reflexivity.
  - cbn [removelast length]. cbn [removelast length] in IH. rewrite IH by discriminate. cbn. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma disjoint_from_sub : forall W A n A' n', disjoint_from W A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  disjoint_from W A' n'.
Proof.
  induction W as [|[lo hi] W IH]; intros A n A' n' H H1 H2 H3; cbn in *; [exact I|].
  destruct H as [D H]. split; [lia|]. eapply IH; eauto.
Qed.

Lemma junk_frame : forall W m m' A n, junk_at m A n -> munch W m m' -> wmono asegs m m' ->
  (0 < n -> disjoint_from W A n) -> junk_at m' A n.
Proof.
  intros W m m' A n [bs H] MU WM D. exists bs.
  pose proof H as H0. destruct H0 as [[[L _] [B0 [B1 B]]] [W0 [W1 WR]]]. cbn in L, B1, W1.
  destruct (Z.lt_ge_cases 0 n).
  - eapply rw_cells_transport; [exact H | exact MU | exact WM |]. cbn [cells_size csize]. rewrite Nat.add_0_r.
    rewrite Z2Nat.id by lia. exact (D ltac:(lia)).
  - assert (bs = []) as -> by (destruct bs; [reflexivity| cbn in L; lia]).
    split; [split; [cbn; lia|]|]; unfold bytes_at, wr_at; cbn.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.

Lemma fill_frame : forall W m m' A n v, fill_at m A n v -> munch W m m' -> wmono asegs m m' ->
  (0 < n -> disjoint_from W A n) -> fill_at m' A n v.
Proof.
  intros W m m' A n v H MU WM D. unfold fill_at in *.
  destruct (Z.lt_ge_cases 0 n).
  - eapply rw_cells_transport; [exact H | exact MU | exact WM |]. cbn [cells_size csize]. rewrite Nat.add_0_r.
    rewrite Z2Nat.id by lia. exact (D ltac:(lia)).
  - pose proof H as HH. destruct HH as [[[L _] [B0 [B1 B]]] [W0 [W1 WR]]]. cbn in L, B1, W1.
    replace (Z.to_nat n) with 0%nat in * by lia. cbn [repeat] in *.
    split; [split; [cbn; lia|]|]; unfold bytes_at, wr_at; cbn.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.

Lemma cells_frame : forall W m m' A cs, rw_cells asegs m A cs -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W A (Z.of_nat (cells_size cs)) -> rw_cells asegs m' A cs.
Proof. intros. eapply rw_cells_transport; eauto. Qed.

Lemma u64arr_frame : forall W m m' A ws, u64arr asegs m A ws -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W A (8 * Z.of_nat (length ws)) -> u64arr asegs m' A ws.
Proof. intros. eapply u64arr_transport; eauto. Qed.
Lemma u32arr_frame : forall W m m' A ws, u32arr asegs m A ws -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W A (4 * Z.of_nat (length ws)) -> u32arr asegs m' A ws.
Proof. intros. eapply u32arr_transport; eauto. Qed.

(* [comment removed for export] *)
Lemma fill_cons : forall m A n v, 0 <= v < 256 -> 0 <= n ->
  rw_cells asegs m A [C1 (Z_to_bv 8 v)] -> fill_at m (A + 1) n v -> fill_at m A (1 + n) v.
Proof.
  intros m A n v Hv Hn H1 H2. apply (fill_merge m A 1 n v); [| exact H2 | lia | lia].
  unfold fill_at. cbn [Z.to_nat Pos.to_nat repeat Pos.iter_op].
  eapply rw_cells_recast; [exact H1 | cbn; tauto | reflexivity | reflexivity].
Qed.

(* [comment removed for export] *)
Lemma cb_app : forall m A n1 bs1 n2 bs2,
  rw_cells asegs m A [CB n1 bs1] -> rw_cells asegs m (A + Z.of_nat n1) [CB n2 bs2] ->
  rw_cells asegs m A [CB (n1 + n2) (bs1 ++ bs2)].
Proof.
  intros m A n1 bs1 n2 bs2 H1 H2.
  assert (H : rw_cells asegs m A ([CB n1 bs1] ++ [CB n2 bs2])).
  { apply rw_cells_app. split; [exact H1|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact H2. }
  pose proof (rw_cells_merge asegs m A [] ([CB n1 bs1] ++ [CB n2 bs2]) []) as M.
  rewrite !app_nil_r in M. cbn [app] in M, H. specialize (M H). cbn [cells_size cells_bytes csize cbytes app] in M.
  rewrite app_nil_r, Nat.add_0_r in M. exact M.
Qed.

Lemma cb_of_C1 : forall m A (b : byte), rw_cells asegs m A [C1 b] -> rw_cells asegs m A [CB 1 [b]].
Proof. intros m A b H. eapply rw_cells_recast; [exact H | cbn; tauto | reflexivity | reflexivity]. Qed.

Lemma cb_of_fill : forall m A n v, fill_at m A n v ->
  rw_cells asegs m A [CB (Z.to_nat n) (repeat (Z_to_bv 8 v) (Z.to_nat n))].
Proof. intros m A n v H. exact H. Qed.

Lemma cb_nil : forall m A n bs, rw_cells asegs m A [CB n bs] -> rw_cells asegs m (A + Z.of_nat n) [CB 0 []].
Proof.
  intros m A n bs H. pose proof H as H0. destruct H0 as [[[L _] [B0 [B1 _]]] [W0 [W1 _]]]. cbn in L, B1, W1.
  rewrite app_nil_r in B1. rewrite L in B1. rewrite Nat.add_0_r in W1.
  split; [split; [cbn; tauto|]|]; unfold bytes_at, wr_at; cbn.
  - split; [lia|]. split; [lia|]. intros i Hi. lia.
  - split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
End CANSEC1.
Ltac dforall H :=
  lazymatch type of H with
  | Forall _ (_ :: _) => let A := fresh "D" in pose proof (Forall_inv H) as A; cbn [fst snd] in A;
                         apply Forall_inv_tail in H; dforall H
  | _ => clear H
  end.

Section CANSEC2. Context {rc : runConstT}.
Section Frames.
Variables (L : alayout) (W : list (Z * Z)) (m m' : amem).
Hypothesis MU : munch W m m'.
Hypothesis WM : wmono asegs m m'.

Ltac xcell := eapply cells_frame; [eassumption | exact MU | exact WM | cbn -[Z.add Z.mul]; assumption].

(* [comment removed for export] *)
Definition rt_hulls : list (Z * Z) :=
  [(0xd0158, 8); (0xd0168, 48); (0xd0198, 8); (0xd0ce0, 8); (0xd0dd0, 8); (0xd2028, 16);
   (0xd6138, 13); (0xd6178, 20); (0xd61a4, 12); (0xd61cd, 1); (0xd8978, 8); (0xd81dc, 1);
   (0xd81e0, 1); (0xd81e4, 4); (0xd9658, 2); (0xd9660, 24); (0xd967c, 4); (0x15abe0, 3);
   (0x168420, 8); (0x16a440, 16); (0x16a4c8, 8); (0x16a4ca, 1); (0x16a520, 8); (ATP88, 8); (ATSD, 8);
   (0x65bb48, 4); (al_ctx L + 8, 4); (al_ctx L + 152, 8)]%Z.

Lemma arep_rt_frame : arep_rt L m -> Forall (fun p => disjoint_from W (fst p) (snd p)) rt_hulls -> arep_rt L m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_ARepFrame ()) [] "#$_hp%1p%2p%3p%4p'2g0000S10p,1Lp,1mO2g001ZS11g002;g002[S12Q12O2S13Q13g0039S14p,1Wg004cQ!sE$f0O3g005@!s5,O3i201ppB0120S15g005]!sL$7\S16Q13Q!s;$8;S17!s]%g008[S18g0099S19Q!s%$g009^S1:Q1:!s7$!s+/!s%5!sD&g00:CS1;O1O1S1<O1S1=O1S1>O1S1?!s<%@O1!s$%S1A!s,%B!s8'!s>'CQ18!t'-!su&DO1S1EO1S1FO4S1Gg00:hS1H!uJ$!uB&!s_1!u&+!t04I!sO1!tx$JO1S1K!sH$4S1LQ!t$B:!s2-A!t-1!t2%MQ!tw%N!sp@!sv/:!s51!vH&S1O!t,5O1S1P!t/&Q!t/C:!t21!su:R!su&SQ!vrH9!s%7:Q!xU%!t&3T!s51U!sz'!x=$VO1S1WO4S1X!w;F:!tX1!sD2>!tH3YO1S1ZO!t`4[!t&$=!x[%\!tFI:Q!sp7]!sT-!tb%!zo&^O1S1_O1S1`!t5%a!t5=!uL2:Q!u/%b!t=5c!s\$J!sx%d!sx7!x]/!s{+!sp6e!sT$;!sp%f!uyL!t|5!s2+=!t%'gO1S1h!tA3!tK/i!z+&j!v2@:!uD1!t=/!t+0S1k!t/3l!uT/m!}:I!sk&S1n!sn,o!sn/p!t|@!s\-q!s@$DO1S1rO4S1s!#3UH:!s87g!uQ3t!s3/u!s,%v!sx'!z;&wO4S1x!umItO1S1yO1S1z!t$/{!sU$K!up%|!wnF!si$}!si/~Q!uu$20!#5ZN!v+2!xo/_O1!s$ES21!{n'!v'$O4S22!tOI!s5D:Q!~5$23!t9'4O!tZB5!{O%26!tPF!tD2!x|-!t6/S27O1S28!t<79Q1WO4S2:!#7kE!vt'28O1S2;!sm/<!s/'=!u4&>!sv::Q!sR,?!|8-2@!w7O:Q27!uD5O1S2A!tN&B!su2g00;HS2C!sE&D!sE5=1S2E!sE&F!v+L!z$+!s/+!s;5J!ty7!s$7S2G!{f&H!tn5>YS2Ig00?6S2Jp,1LO1Q1FO2S2K!s[&!#?i32IQ!sQ,!#3F4D!tL02S2!#?h%2Ng00@`S2OQ13O1S2PO3S2QO3S2RO3S2SO3S2TO3S2UO3S2VO3S2WO3S2XO3S2YO3S2ZO3S2[O3S2\O3S2]O3S2^O3S2_O3S2`O3S2aO3S2bO3S2cO3S2dO3S2eO3S2fO3S2gO3S2hO3S2iO3S2jO3S2kf0O5Q15Q1GO1g00A@S2l!ug$5Q1GQ2kf1O5Q11!s9&2kO3Q!#FA&Q1LQ2j!sg+LO1Q!sb,!sA$!sb1j!sb0NQ2i!sb+N!sb0!sA$!sb1i!sb0QQ2h!sb+Q!sb0!sA$!sb1h!sb0SQ2g!sb+S!sb0!sA$!sb1g!sb0XQ2f!sb+X!sb0!sA$!sb1f!sb0\Q2e!sb+\!sb0!sA$!sb1e!sb0aQ2d!sb+a!sb0!sA$!sb1d!sb0dQ2c!sb+d!sb0!sA$!sb1c!sb0fQ2b!sb+f!sb0!sA$!sb1b!sb0jQ2a!sb+j!sb0!sA$!sb1a!sb0mQ2`!sb+m!sb0!sA$!sb1`!sb0pQ2_!sb+p!sb0!sA$!sb1_!sb0sQ2^!sb+s!sb0!sA$!sb1^!sb0xQ2]!sb+x!sb0!sA$!sb1]!sb0|Q2\!sb+|!sb0!sA$!sb1\!sb/20Q2[!sb'20!sb/!sA%!sb1[!sb02Q2Z!sb+2!sb0!sA$!sb1Z!sb06Q2Y!sb+6!sb0!sA$!sb1Y!sb0:Q2X!sb+:!sb0!sA$!sb1X!sb0>Q2W!sb+>!sb0!sA$!sb1W!sb0@Q2V!sb+@!sb0!sA$!sb1V!sb0BQ2U!sb+B!sb0!sA$!sb1U!sb0DQ2T!sb+D!sb0!sA$!sb1T!sb0FQ2S!sb+F!sb0!sA$!sb1S!sb0HQ2R!sb+H!sb0!sA$!sb1R!sb0LQ2Q!sb+!#8&/!sA%!sb1Q!sb0NQ2P!sb+!#8&/!sA%!sb1PO3g00AdS2mg00B?S2ng00CcS2op,1mQ1CQ1Hg00EKS2pg00FnS2qg00HQS2rg00I7S2s!#<u&V!#>3$tO1S2uQ25O!{=$OQ2pO1O3S2vO4S2wQ2mQ2nQ!t/'IQ1HQ2pQ2qQ2rQ2u!#@&6!s+$!#C$-!#=z&O1!sd4]!s<8i!s<8!t82z!t%B!#CH1}!sUB{!uv1!s$,S2xO4S2y!v$2M!t?C:Q!#VG0!v~3zO4S2{!s|2P!s|7:Q!#MN$!sh3|O4S2}!sh2R!sh4WO2S2~!sa030O4S31!sa2U!uIF!#LT-!s/2:!#N=$1O1S32!up01!u~4!t7<:!t7:!s2$!s}D!x,-S33O4S34!uZ2[!tI2g00IUQ1w!tQ'`!sr&!ts+g00J2S35Q!va$!sc%35!v?:9Q2tO!uw$6!s,%7O1S38O1O2S39!sy-KUS3:!sk$s!#\F$3;!#KV'2O1S3<!wt/=!zH&3>O4S3?!uI2]!s|+M8S3@!yO1!s%}!~?&S3A!wY;S3B!sA;!sI,C!y$0!u5/!vb$!sA:7!sA4!wd-@Q!w2$!~&4S3DO4S3E!v^2c!t/619Q!w}$!x#$F!tR4g00N[S3GO2S3HO1S3I!sj9!vL+!#T1&!sy%!tk3S3JO4S3K!tg2eQ3=O4S3L!s>2i!}^C!s%C!w^E!#3q13MO4S3N!tV2l!tn&O!s>2o!s>&P!s>2q!vC'I!t%/QO4S3R!sQ2v!sQ'<Q3=O3S3SO4S3T!sL2{!v#7!{'O!z<$!s$>S3U!#4_2!x^%V!tn'V!#3z0WO3S3XO4S3Y!tz2~!y|:AO1S3Z!w85[O4S3\!sk12!zF+:Q2rQ3;Q3G!#35$]!vN,!s/&]!yy3^O4S3_!sw25!uO-F!tO1`O4S3a!sV29Q3WO4S3b!s>2=!zQc1!#8;1!s%F3Z!x'A!s$H!w<2cO4S3d!uS2?!{6&e!s>2A!z=c!s%%!yz$!s$E!tx2fO4S3g!t`2C!t`32E!s^3hO4S3i!s^2E!s^4!#ZX%!sd3jO4S3k!sd2GQ!}{%l!s>2K!s>&!s;0!#An2g00O9!t;9nO4S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2S40O2S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48O2S49O2S4:Q!#{D&2m'O2S4;fiQ2wQ4:!uf$yQ49Q4;f0!s1&2mQ2{Q48!s:&!s1$2mQ2}Q47!s:&!s1$2mQ31Q46!s:%!s1%2mQ34Q45!s:&!s1$2mQ3?Q44!s:&!s1$2mQ3EQ43!s:&!s1$2mQ3KQ42!s:&!s1$2mQ3LQ41!s:&!s1$2mQ3NQ40!s:&!s1$2mQ3OQ3~!s:&!s1$2mQ3PQ3}!s:&!s1$2mQ3RQ3|!s:&!s1$2mQ3TQ3{!s:&!s1$2mQ3YQ3z!s:&!s1$2mQ3\Q3y!s:&!s1$2mQ3_Q3x!s:&!s1$2mQ3aQ3w!s:&!s1$2mQ3bQ3v!s:&!s1$2mQ3dQ3u!s:&!s1$2mQ3eQ3t!s:&!s1$2mQ3gQ3s!s:&!s1$2mQ3iQ3r!s:&!s1$2mQ3kQ3q!s:&!s1$2mQ3lQ3p!s:&!s1$2mQ3mQ3o!s:&mQ3og00PaS4<!{N'2m'Q1CQ2vO!#EU-!s<$IQ2xO4S4=!s?3MQ2zO4S4>!s?3PQ2|O4S4?!s?3RQ30O4S4@!s?3UQ33O4S4A!s?3[Q3>O4S4B!s?3]Q3DO4S4C!s?3cQ3JO4S4D!s?3!#@&%4E!s?3iQ3MO4S4F!s?3!#>l%4G!s?3!#>m%4H!s?3q!#3F$4I!s?3vQ3SO4S4J!s?3{Q3XO4S4K!s?3~Q3[O4S4L!s?221Q3^O4S4M!s?35Q3`O4S4N!s?3!#;I%4O!s?3=Q3cO4S4P!s?3!#96%4Q!s?3AQ3fO4S4R!s?3CQ3hO4S4S!s?3EQ3jO4S4T!s?3!#7&%4U!s?3!#7'%4V!s<0MQ3nO4S4WO2S4XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`O2S4aO2S4bO2S4cO2S4dO2S4eO2S4fO2S4gO2S4hO2S4iO2S4jO2S4kO2S4lO2S4mO2S4nO2S4oO2S4pO2g00Q<S4qp,1Wp,1m!wu&CQ2vp+01Zp,2MUp,2WMp+02TQ!$2t$Q1Cg00RoS4rg00SOS4sQ2vO1O1O3eO9Q4<Q4=Q4pQ!t#4IQ2xp+01V!t#1R!t#+IQ4rQ4sQ2x!su1>Q4o!su5MQ2zp+01R!su1P!su+M!su'z!su1?Q4n!su5PQ2|p+01N!su1N!su+P!su'|!su1@Q4m!su5RQ30p+01J!su1L!su+R!su&30!su1AQ4l!su5UQ33p+01F!su1J!su+U!su'3!su1BQ4k!su5[Q3>p+01B!su1H!su+[!su'>!su1CQ4j!su5]Q3Df}!sr1F!sr+]!sr'D!sr1DQ4i!sr5cQ3Jfy!sr1D!sr+c!sr'J!sr1EQ4h!sr5eQ3=fu!sr1B!sr+e!sr'=O1O1S4t!su,FQ4g!su5iQ3Mfq!su1@!su+i!su'M!ti1GQ4f!sr5lQ3=fm!sr1>!sr+lQ!t\/HQ4e!sh5oQ3=fi!sh1<!sh+o!sh0IQ4d!sh5qQ3Qfe!sh1:!sh+q!uF'Q!v=%u!su,JQ4c!su5vQ3Sfa!su18!su+v!su'S!v=1KQ4b!sr5{Q3Xf]!sr16!sr+{!sr'X!sr1LQ4a!sr5~Q3[fY!sr14!sr+~!sr'[!sr1MQ4`!sr421Q3^fU!sr12!sr'21!sr'^!sr1NQ4_!sr55Q3`fQ!sr10!sr+5!sr'`!sr1OQ4^!sr59Q3WfM!sr01n!sr+9!sr'W!sr1PQ4]!sr5=Q3cfI!sr1l!sr+=!sr'c!sr1QQ4\!sr5?Q3=fE!sr1j!sr+?!zc0RQ4[!sh5AQ3ffA!sh1h!sh+A!t\'f!t\1SQ4Z!sr5CQ3hf=!sr1f!sr+C!sr'h!sr1TQ4Y!sr5EQ3jf9!sr1d!sr+E!sr'j!sr1UQ4X!sr5GQ3Qf5!sr1b!sr+GQ!}2/VQ4W!sh5KQ3Qf1!sh1`!sh+K!sh,!s_3MQ3nf0!s_1^!s_+!#<1&3n!u=+O4!s$WQ4;ei213R28pB0121i223R27!s3$2f1f0O2n20010!s#$12!s/&i231H!sK$3i243R26!s3$4!sX'11!sX3!sS'53R25!s3$5!t,+!sS<63R24!s3$6!sSE73R23!s3$7!tUE83R22!s3$8!sSE93R21!s3$9!sSE:3R2!s3%:!sSE;3R19!s3$;!sSE<3R1!wm%<!sSE=3R1!x5%=!sSE>3R1!x0%>!sSE?3R1!x0%?!sSE@3R1!x0%@!sSEA3R1!x0%A!sSEB3R1!x0%B!sSEC3R1!x0%C!sSED3R1!s3%D!sSEE2R!x/%E!sREF2R!x-%F!sREG2R!x,%G!sREH2R!x+%H!sREI2R!x'%I!sREJ2R!x&%J!sREK2R!x%%K!sREL2R!x$%L!sREM2R!x#%M!sR=i2N3CLRpB212Ni2O3D26!s3$O!s9'P3D25!s3$P!s9'Q3D24!s3$Q!s9'R3D23!s3$!sr+S3D22!s3$S!s9'T3D21!s3$T!s9'U3D20!s3$U!s9'V3D19!s3$V!s9'W3D18!s3$W!s9'X3D17!s3$X!s9'Y3D1!u4%Y!s9'Z3D1!u4%Z!s9'[3D1!u4%[!s9'\3D1!u4%\!s9']3D1!u4%]!s9'^3D1!u4%^!s9'_3D1!u4%_!s9'`2D!u3%`!s8'a2D!u2%a!s8'b2D!u1%b!s8'c2D!u0%c!s8'd2D!u/%d!s8'e2D!u-%e!s8'f2D!u,%f!s8'g2D!u+%g!s8'h2D!u'%h!s8'i2D!u&%i!s8'j1D!s1$j!yE$Ni2k2RT!s2$ko").
Qed.

(* [comment removed for export] *)
Lemma arelro_frame : arelro m -> disjoint_from W ARELRO_LO (ARELRO_HI - ARELRO_LO) -> arelro m'.
Proof.
  intros R D i Hi. unfold arelro in R. rewrite <- (R i Hi).
  pose proof (MU (wa i)) as E. rewrite wa_unsigned in E by (unfold ARELRO_LO, ARELRO_HI in Hi; lia).
  apply E. eapply disjoint_outside; [exact D| lia].
Qed.

(* [comment removed for export] *)
Lemma azero_frame : forall A n, azero m A n -> munch W m m' -> wmono asegs m m' ->
  (0 < n -> disjoint_from W A n) -> azero m' A n.
Proof.
  intros A n [Z0 WR] MU' WM' D. split.
  - intros i Hi. rewrite <- (Z0 i Hi). pose proof WR as (W0 & W1 & _).
    pose proof (MU' (wa (A + i))) as E. rewrite wa_unsigned in E by lia. apply E.
    eapply disjoint_outside; [apply D; lia | lia].
  - eapply wr_at_transport; [exact WR | exact WM'].
Qed.

Lemma ashadow_avail_frame : forall st st' c,
  ashadow_avail L st m c ->
  c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
  c_mapped_free_array (get_cls st' c) = c_mapped_free_array (get_cls st c) ->
  (0 < shlen (K_FREEARR_OFF - c_mapped_user (get_cls st c)) ->
     disjoint_from W (shad (aregion L c + c_mapped_user (get_cls st c))) (shlen (K_FREEARR_OFF - c_mapped_user (get_cls st c)))) ->
  (0 < shlen (K_FREEARR_MAX - c_mapped_free_array (get_cls st c)) ->
     disjoint_from W (shad (afreearr L c + c_mapped_free_array (get_cls st c))) (shlen (K_FREEARR_MAX - c_mapped_free_array (get_cls st c)))) ->
  ashadow_avail L st' m' c.
Proof.
  intros st st' c [Z1 Z2] E1 E2 D1 D2. unfold ashadow_avail. cbv zeta. rewrite E1, E2.
  split; [eapply azero_frame; [exact Z1 | exact MU | exact WM | exact D1] | eapply azero_frame; [exact Z2 | exact MU | exact WM | exact D2]].
Qed.

Lemma arep_rt2_frame : arep_rt2 m -> disjoint_from W 0x16a5ac 1 -> disjoint_from W 0x16a538 8 -> disjoint_from W 0xd1ee8 8 -> arep_rt2 m'.
Proof. intros (R1 & R2 & R3) D1 D2 D3. split; [xcell|]. split; xcell. Qed.

(* [comment removed for export] *)
Definition rt3_hulls : list (Z * Z) :=
  [(0xd1f18, 16); (0xd1ef8, 8); (0xd1f00, 8); (0xd1fd8, 8); (0xd1ee8, 8); (0x16a4f8, 8); (0x16a5a0, 8);
   (0xd8980, 4); (0xd61d8, 1); (0x168418, 4);
   (0xd0158, 16); (0xd2068, 8); (0x168420, 8); (0x16a580, 8); (0x16a598, 8); (0x67bdf8, 8)]%Z.   (* [comment removed for export] *)
Lemma arep_rt3_frame : arep_rt3 m -> Forall (fun p => disjoint_from W (fst p) (snd p)) rt3_hulls -> arep_rt3 m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_ARepFrame ()) [] "#$/Dp%1p%2p%3p'2g00U6S10p,1mO1g001ZS11g002;g002[S12Q12O2S13Q13g0039S14p,1Wg004cQ!sE$f0O3g005@!s5,O3i201ppB0120S15g00Va!sL$7\S16Q13Q!s;$8;S17!s]%g008[S18g0099S19Q!s%$g009^S1:Q1:Q!s:'Q!s5&!s%+!s>/9Q1:g00:CS1;O1O1S1<O1S1=O1S1>O1S1?O1S1@O1!s$%S1AO1S1B!s4'C!s?'!s5%DQ18!t--9Q!s{'EO1S1FO1S1GO1S1HO4S1Ig00:hS1J!uU$!uM&!sg1!u/5A!t;,K!tJ1L!sa$!t2$MO4S1NQ!t$?!s%%!u52OQ!sa%PQ!tcE!s/+B!sj/!sp'Q!sp&R!spC9Q!u>3S!sa&TQ!v8Q9!s/4:!t}1;!t61U!s3/V!sB/!s=,W!tZ&X!vjF!t</!su&S1Y!sx3Z!sx&[!sxF!w52!uW/!s2%=!u&5!s$3S1\!t%$!z?$]O4S1^!xKO:!tZ7>!tCE_!s|$;O1O4S1`!t@I!t72!s2+U!t,5a!s73bQ!uS%c!uSL9!tE4!~C&S1d!t?3!s?'eQ!}p%f!{<F!uM8!s>%?!t-9!t6,g!y;&h!z5I!v+4i!sf&j!y{IYO1S1k!si1l!si&m!voF!sa2n!sa&o!}wO:!s;4!s55<O1S1pO1S1q!uh3r!s71!sA/s!t]&tg00@`S1uQ13O1S1vO3S1wO3S1xO3S1yO3S1zO3S1{O3S1|O3S1}O3S1~O3S20O3S21O3S22O3S23O3S24O3S25O3S26f0O5Q15Q1IO1g00A@S27!#:S$Q1IQ26f1O5Q11!s9&26O3Q!#:t&Q1NQ25!sg+NO1Q!sb,!sA$!sb15!sb0PQ24!sb+P!sb0!sA$!sb14!sb0RQ23!sb+R!sb0!sA$!sb13!sb0TQ22!sb+T!sb0!sA$!sb12!sb0XQ21!sb+X!sb0!sA$!sb11!sb0[Q20!sb+[!sb0!sA$!sb10!sb0^Q1~!sb+^!sb0!sA$!sb01~!sb0`Q1}!sb+`!sb0!sA$!sb1}!sb0cQ1|!sb+c!sb0!sA$!sb1|!sb0fQ1{!sb+f!sb0!sA$!sb1{!sb0hQ1z!sb+h!sb0!sA$!sb1z!sb0jQ1y!sb+j!sb0!sA$!sb1y!sb0mQ1x!sb+m!sb0!sA$!sb1x!sb0oQ1w!sb+o!sb0!sA$!sb1w!sb0tQ1v!sb+t!sb0!sA$!sb1vO3g00AdS28g00B?S29g00CcS2:p,1mQ1DQ1Jg00EKS2;g00FnS2<g00HQS2=g00I7S2>!#4{&GO1O1S2?O1S2@!#5>,:!#5>B!#8}'pO1S2AO1S2B!#4y:!s$&2O1Q1JQ2;Q2<Q2=Q!t?6!t02!#;@32!#Dt+2C!t7AuQ2;O1O3O3S2DO4S2EQ28Q29Q!vE'L!t[@9!uk=!s2+q!tP<!tX8S2FO4S2G!tV2O!tV=!w78!v#%!utJS2HO4S2I!tB2Q!wOC!wI2!v+1!xX%S2J!tR<!tT4KO4S2L!tT2S!wHX9Q!tGOMO4S2N!tG2W!w9@!s%g!|`%O!tf,S2P!u'>!s$3!u;2QO4S2R!u;2Z!u;7:!t`:!s>~!s>B!u{/!s$%S2S!s95T!s93!s$X!vV2UO4S2V!vV2\!vV%g00M8S2W!v[-;!sh5XO4S2Y!sh2_!sh+KU!se$>!#Qu$2Z!sm;[O4S2\!sm2b!x/'!tR&g00N[!s`3]O4S2^!s`2e!xi4i!#6\7g!#5a4_O4S2`!sv2g!#41H:Q!#K$5!t~2aO4S2b!t-2i!t-6!{v$!sc2cO4S2d!sc2l!}cO!zF;9Q!yxJ!t`2eO4S2f!t`2n!#3E~!s%;!uP>S!uNF!s$U!v$2gO4S2hQ28g00XaS2ig00Y;g00Y[Q2ZO!}{$jQ2j!vG/!y\;!#8%-!#Lo<2k!|v+Z>g00[aS2lQ!s%7g00\@!sf3f0O2!u7/mO4i212cbpB0121O2S2n!t{/sQ!z>%oO2S2pO2S2qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~Q10p,2m'O1fQQ2EQ2~!ya$GQ2}!sA-0!s8&28Q2IQ2|!sA1!s8$28Q2LQ2{!sA1!s8$28Q2NQ2z!sA1!s8$28Q2RQ2y!sA1!s8$28Q2VQ2x!sA1!s8$28Q2YQ2w!sA1!s8$28Q2\Q2v!sA1!s8$28Q2^Q2u!sA1!s8$28Q2`Q2t!sA1!s8$28Q2bQ2s!sA1!s8$28Q2dQ2r!sA1!s8$28Q2fQ2q!sA1!s8$28Q2hQ2p!sA1!s8$28Q2nQ2o!sA1nQ2og00PaS30!x}'2m'Q1DQ2DO4!~Y-!s<$LQ2FO4S31!s?3OQ2HO4S32!s?3QQ2KO4S33!s?3SQ2MO4S3!t24WQ2QO4S35!s?3ZQ2UO4S36!s?3\Q2XO4S37!s?3_Q2[O4S38!s?3bQ2]O4S39!s?3eQ2_O4S3:!s?3gQ2aO4S3;!s?3i!|G%3<!s?3lQ2eO4S3=!s?3nQ2gO4S3>!s?$iQ!#3?/2m'Q2kQ2mO4!}`+3?!sf0!}a&3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2S3MO2S3NO2g00Q<S3Op,1Wp,1m!t6&DQ2Dfmp,2MUp,2WMp+01PQ!#m-$Q1Dg00RoS3Pg00SOS3QQ2DO1O1O3eO9Q30Q31Q3NQ!s|4LQ2Ffi!s|1N!s|+LQ3PQ3QQ2F!sr12Q3M!sr5OQ2Hfe!sr1L!sr+O!sr'H!sr13Q3L!sr5QQ2Kfa!sr1J!sr+Q!sr'K!sr14Q3K!sr5SQ2Mf]!sr1H!sr+S!sr'M!sr15Q3J!sr5WQ2QfY!sr1F!sr+W!sr'Q!sr16Q3I!sr5ZQ2UfU!sr1D!sr+Z!sr'U!sr17Q3H!sr5\Q2XfQ!sr1B!sr+\!sr'X!sr18Q3G!sr5_Q2[fM!sr1@!sr+_!sr'[!sr19Q3F!sr5bQ2]fI!sr,f}!so+b!so']!so1:Q3E!so5eQ2_fE!so-{!so+e!so'_!so1;Q3D!so5gQ2afA!so-y!so+g!so'a!so1<Q3C!so5iQ2cf=!so-w!so+i!so'cO1O1S3R!sr,=Q3B!sr5lQ2ef9!sr-u!sr+l!sr'e!tc1>Q3A!so5nQ2gf5!so-s!so+n!so'g!so1?Q3@g00\_!si$O1!s{5sQ2cf0!s{-q!s{+sQ!uS&O4!s$A!#;/+ei223R17pB0122i233R16!s3$3f1f0O2n21110!s#$12!s/&i241H!sK$4i253R15!s3$5!sX=!sS'63R1!#7c$6!sSE73R13!s3$7!sSE83R12!s3$8!sSE93R11!s3$9!sSE:3R1!s3%:!sSE;2R9!s2$;!sRE<2R8!s2$<!sRE=2R!wj%=!sRE>2R!x1%>!sRE?2R!x'%?!sRE@2R!x&%@!sREA2R!x%%A!sREB2R!x$%B!sREC2R!x#%C!z]?D3CLRpB212Di2E3D14!s3$E!s9'F3D13!s3$F!s9'G3D12!s3$G!s9'H3D11!s3$H!s9'I3D10!s3$I!s9'J2D9!s2$J!s8'K2D8!s2$K!s8'L2D7!s2$L!s8'M2D6!s2$M!s8'N2D5!s2$N!s8'O2D!u-%O!s8'P2D!u,%P!s8'Q2D!u+%Q!s8'R2D!u'%!uw+S2D!u&%S!s8'T1D!s1$T!vi$Di2U2R!s2%Uo").
Qed.

(* [comment removed for export] *)
Lemma ainstance_frame : forall st st',
  ainstance L st m -> a_nres st' = a_nres st -> a_nsec st' = a_nsec st ->
  disjoint_from W (AINSTANCE + 32) 96 -> disjoint_from W (AINSTANCE + 680) 1 -> disjoint_from W (AINSTANCE + 984) 1 ->
  ainstance L st' m'.
Proof.
  intros st st' (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9) E1 E2 D1 D2 D3. unfold ainstance. rewrite E1, E2.
  pose proof (disjoint_from_sub W _ _ (AINSTANCE + 40) 4 D1 ltac:(lia) ltac:(lia) ltac:(lia)) as Df.
  pose proof (disjoint_from_sub W _ _ (AINSTANCE + 56) 1 D1 ltac:(lia) ltac:(lia) ltac:(lia)) as Dg.
  pose proof (disjoint_from_sub W _ _ (AINSTANCE + 32) 8 D1 ltac:(lia) ltac:(lia) ltac:(lia)) as Da.
  pose proof (disjoint_from_sub W _ _ (AINSTANCE + 48) 8 D1 ltac:(lia) ltac:(lia) ltac:(lia)) as Db.
  pose proof (disjoint_from_sub W _ _ (AINSTANCE + 64) 8 D1 ltac:(lia) ltac:(lia) ltac:(lia)) as Dc.
  pose proof (disjoint_from_sub W _ _ (AINSTANCE + 72) 8 D1 ltac:(lia) ltac:(lia) ltac:(lia)) as Dd.
  pose proof (disjoint_from_sub W _ _ (AINSTANCE + 112) 16 D1 ltac:(lia) ltac:(lia) ltac:(lia)) as De.
  repeat lazymatch goal with |- _ /\ _ => split end; xcell.
Qed.

(* [comment removed for export] *)
Lemma aregion_cells_frame : forall st st' c,
  aregion_cells L st m c ->
  c_num_freed (get_cls st' c) = c_num_freed (get_cls st c) ->
  c_mapped_free_array (get_cls st' c) = c_mapped_free_array (get_cls st c) ->
  c_allocated_user (get_cls st' c) = c_allocated_user (get_cls st c) ->
  c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
  disjoint_from W (aregion_info L c) 128 ->
  aregion_cells L st' m' c.
Proof.
  intros st st' c RC E1 E2 E3 E4 D. unfold aregion_cells in *. cbv zeta in *. rewrite E1, E2, E3, E4.
  destruct RC as (A1 & A2 & A3 & A4 & A5).
  pose proof (disjoint_from_sub W _ _ (aregion_info L c) 16 D ltac:(lia) ltac:(lia) ltac:(lia)) as Da.
  pose proof (disjoint_from_sub W _ _ (aregion_info L c + 16) 48 D ltac:(lia) ltac:(lia) ltac:(lia)) as Db.
  pose proof (disjoint_from_sub W _ _ (aregion_info L c + 64) 4 D ltac:(lia) ltac:(lia) ltac:(lia)) as Dc.
  pose proof (disjoint_from_sub W _ _ (aregion_info L c + 68) 1 D ltac:(lia) ltac:(lia) ltac:(lia)) as Dd.
  pose proof (disjoint_from_sub W _ _ (aregion_info L c + 72) 56 D ltac:(lia) ltac:(lia) ltac:(lia)) as De.
  split; [xcell|]. split; [xcell|]. split; [eapply junk_frame; [exact A3 | exact MU | exact WM | intros _; exact Dc]|].
  split; [xcell|]. eapply junk_frame; [exact A5 | exact MU | exact WM | intros _; exact De].
Qed.

(* [comment removed for export] *)
Lemma afreearray_frame : forall st st' X X' c,
  afreearray L st X m c ->
  c_num_freed (get_cls st' c) = c_num_freed (get_cls st c) ->
  c_mapped_free_array (get_cls st' c) = c_mapped_free_array (get_cls st c) ->
  xc_free (x_cls X' c) = xc_free (x_cls X c) ->
  Z.of_nat (length (xc_free (x_cls X c))) = c_num_freed (get_cls st c) -> 0 <= c_num_freed (get_cls st c) ->
  disjoint_from W (afreearr L c) (c_mapped_free_array (get_cls st c)) ->
  4 * c_num_freed (get_cls st c) <= c_mapped_free_array (get_cls st c) ->
  disjoint_from W (shad (afreearr L c)) (shlen (c_mapped_free_array (get_cls st c))) ->
  afreearray L st' X' m' c.
Proof.
  intros st st' X X' c FA E1 E2 E3 LEN POS D LE DS. unfold afreearray in *. cbv zeta in *. rewrite E1, E2, E3.
  destruct FA as (A1 & A2 & A3).
  split; [| split].
  - eapply u32arr_frame; [exact A1 | exact MU | exact WM |]. rewrite length_map.
    eapply disjoint_from_sub; [exact D | lia | lia | lia].
  - eapply junk_frame; [exact A2 | exact MU | exact WM |]. intros Hp. eapply disjoint_from_sub; [exact D | lia | lia | lia].
  - eapply junk_frame; [exact A3 | exact MU | exact WM | intros _; exact DS].
Qed.

(* [comment removed for export] *)
Lemma acache_cells_frame : forall st st' X X' c,
  acache_cells L st X m c ->
  c_count (get_cls st' c) = c_count (get_cls st c) -> a_cinit st' = a_cinit st ->
  xc_cache (x_cls X' c) = xc_cache (x_cls X c) ->
  disjoint_from W (acache_addr L c) 80 ->
  acache_cells L st' X' m' c.
Proof.
  intros st st' X X' c [tail (A1 & A2 & A3)] E1 E2 E3 D. unfold acache_cells. cbv zeta.
  rewrite E1, E3, (max_count_eq st st' c E2), E2. exists tail.
  split; [| split; [| exact A3]].
  - eapply cells_frame; [exact A1 | exact MU | exact WM |]. cbn [cells_size csize Nat.add].
    eapply disjoint_from_sub; [exact D | lia | lia | lia].
  - eapply u32arr_frame; [exact A2 | exact MU | exact WM |]. rewrite length_app, length_map.
    eapply disjoint_from_sub; [exact D | unfold acache_addr; lia | lia | lia].
Qed.

(* [comment removed for export] *)
Definition xb_fits (b : xbusy) : Prop :=
  match xb_st b with
  | BBatch => True
  | _ => 0 <= xb_n b /\ 16 <= rz_size (xb_n b) /\ rz_size (xb_n b) + xb_n b <= size_of_class (xb_class b)
  end.

Lemma aslot_busy_frame : forall b,
  aslot_busy L m b -> xb_fits b ->
  disjoint_from W (xb_alloc L b) (size_of_class (xb_class b)) ->
  aslot_busy L m' b.
Proof.
  intros b SB FIT D. unfold aslot_busy, xb_fits in *. cbv zeta in *. unfold xb_hdr, xb_user in *.
  set (AB := xb_alloc L b) in *. set (S := size_of_class (xb_class b)) in *. set (n := xb_n b) in *. set (rz := rz_size n) in *.
  destruct (xb_st b).
  - destruct FIT as (N & RZ & FIT). destruct SB as (LH & [stb [E HDR]] & UJ). split; [| split].
    + intros H16. destruct (LH H16) as [LC J]. split.
      * eapply cells_frame; [exact LC | exact MU | exact WM |]. cbn [cells_size csize Nat.add]. eapply disjoint_from_sub; [exact D | lia | lia | lia].
      * eapply junk_frame; [exact J | exact MU | exact WM |]. intros Hp. eapply disjoint_from_sub; [exact D | lia | lia | lia].
    + exists stb. split; [exact E|]. eapply cells_frame; [exact HDR | exact MU | exact WM |]. cbn [cells_size csize Nat.add].
      eapply disjoint_from_sub; [exact D | lia | lia | lia].
    + eapply junk_frame; [exact UJ | exact MU | exact WM |]. intros Hp. eapply disjoint_from_sub; [exact D | lia | lia | lia].
  - destruct FIT as (N & RZ & FIT). destruct SB as (LH & [stb [E HDR]] & UJ). split; [| split].
    + intros H16. destruct (LH H16) as [LC J]. split.
      * eapply cells_frame; [exact LC | exact MU | exact WM |]. cbn [cells_size csize Nat.add]. eapply disjoint_from_sub; [exact D | lia | lia | lia].
      * eapply junk_frame; [exact J | exact MU | exact WM |]. intros Hp. eapply disjoint_from_sub; [exact D | lia | lia | lia].
    + exists stb. split; [exact E|]. eapply cells_frame; [exact HDR | exact MU | exact WM |]. cbn [cells_size csize Nat.add].
      eapply disjoint_from_sub; [exact D | lia | lia | lia].
    + eapply junk_frame; [exact UJ | exact MU | exact WM |]. intros Hp. eapply disjoint_from_sub; [exact D | lia | lia | lia].
  - eapply junk_frame; [exact SB | exact MU | exact WM | intros _; exact D].
Qed.

(* [comment removed for export] *)
Lemma aslots_update : forall st st' X X' c k0,
  aslots L st X m c ->
  ndist st' c = ndist st c ->
  c_allocated_user (get_cls st' c) = c_allocated_user (get_cls st c) ->
  c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
  (forall k, 0 <= k < ndist st c -> k <> k0 ->
       busy_of X' c k = busy_of X c k /\ disjoint_from W (aslot_addr L c k) (size_of_class c)
    /\ (forall b, busy_of X c k = Some b -> xb_class b = c /\ xb_slot b = k /\ xb_fits b)) ->
  (0 < c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c) ->
   disjoint_from W (aregion L c + c_allocated_user (get_cls st c)) (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c))) ->
  (0 <= k0 < ndist st c ->
     match busy_of X' c k0 with None => junk_at m' (aslot_addr L c k0) (size_of_class c) | Some b => aslot_busy L m' b end) ->
  aslots L st' X' m' c.
Proof.
  intros st st' X X' c k0 [SL UND] E0 E1 E2 OTH DU NEW. unfold aslots. cbv zeta. rewrite E0, E1, E2. split.
  - intros k Hk. destruct (Z.eq_dec k k0) as [->|NE]; [exact (NEW Hk)|].
    destruct (OTH k Hk NE) as (EB & D & WFB). rewrite EB. specialize (SL k Hk).
    destruct (busy_of X c k) as [b|].
    + destruct (WFB b eq_refl) as (C1' & K1 & FIT1).
      eapply aslot_busy_frame; [exact SL | exact FIT1 |].
      unfold xb_alloc. rewrite C1', K1. exact D.
    + eapply junk_frame; [exact SL | exact MU | exact WM | intros _; exact D].
  - eapply junk_frame; [exact UND | exact MU | exact WM | exact DU].
Qed.

(* [comment removed for export] *)
Lemma aslot_shadow_update : forall st st' X X' c k0,
  aslot_shadow L st X m c ->
  ndist st' c = ndist st c ->
  c_allocated_user (get_cls st' c) = c_allocated_user (get_cls st c) ->
  c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
  (forall k, 0 <= k < ndist st c -> k <> k0 ->
       busy_of X' c k = busy_of X c k /\ disjoint_from W (shad (aslot_addr L c k)) (shlen (size_of_class c))) ->
  (0 < shlen (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c)) ->
   disjoint_from W (shad (aregion L c + c_allocated_user (get_cls st c))) (shlen (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c)))) ->
  (0 <= k0 < ndist st c ->
     rw_cells asegs m' (shad (aslot_addr L c k0)) [CB (Z.to_nat (shlen (size_of_class c))) (slot_shadow_bytes (size_of_class c) (busy_of X' c k0))]) ->
  0 <= shlen (size_of_class c) ->
  aslot_shadow L st' X' m' c.
Proof.
  intros st st' X X' c k0 [SL UND] E0 E1 E2 OTH DU NEW POS. unfold aslot_shadow. cbv zeta. rewrite E0, E1, E2. split.
  - intros k Hk. destruct (Z.eq_dec k k0) as [->|NE]; [exact (NEW Hk)|].
    destruct (OTH k Hk NE) as [EB D]. rewrite EB. specialize (SL k Hk).
    eapply cells_frame; [exact SL | exact MU | exact WM |]. cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by exact POS. exact D.
  - eapply fill_frame; [exact UND | exact MU | exact WM | exact DU].
Qed.
End Frames.

(* [comment removed for export] *)
Lemma azero_cb : forall m A n k, azero m A n -> 0 <= k <= n ->
  rw_cells asegs m A [CB (Z.to_nat k) (repeat (Z_to_bv 8 0) (Z.to_nat k))].
Proof.
  intros m A n k [Z0 (W0 & W1 & WR)] Hk. split; [split|].
  - cbn. split; [apply repeat_length| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. rewrite repeat_length. split; [lia|].
    intros i Hi. unfold mrd. rewrite Z0 by lia. symmetry. apply nth_error_repeat. exact Hi.
  - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. split; [lia|]. split; [lia|]. intros i Hi. apply WR. lia.
Qed.
Lemma azero_split : forall m A n k, azero m A n -> 0 <= k <= n -> azero m (A + k) (n - k).
Proof.
  intros m A n k [Z0 (W0 & W1 & WR)] Hk. split.
  - intros i Hi. replace (A + k + i) with (A + (k + i)) by lia. apply Z0. lia.
  - split; [lia|]. split; [lia|]. intros i Hi. replace (A + k + i) with (A + (k + i)) by lia. apply WR. lia.
Qed.

(* [comment removed for export] *)
Lemma busy_of_Some_facts : forall X c k b, busy_of X c k = Some b -> In b (x_busy X) /\ xb_class b = c /\ xb_slot b = k.
Proof.
  intros X c k b Hb. unfold busy_of in Hb. apply find_some in Hb. destruct Hb as [HIn HP].
  apply andb_true_iff in HP. destruct HP as [H1 H2]. apply Z.eqb_eq in H1. apply Z.eqb_eq in H2. auto.
Qed.

Lemma rz_size_ge16 : forall n, 16 <= rz_size n.
Proof.
  intros n. rewrite rz_size_eq. assert (0 <= rz_log n) by (unfold rz_log; repeat (destruct (_ <=? _)); lia).
  assert (1 <= 2 ^ rz_log n) by (apply Z.pow_le_mono_r with (a := 2) in H; [| lia]; rewrite Z.pow_0_r in H; lia). lia.
Qed.

Lemma rounded_size_ge : forall n, n <= rounded_size n.
Proof. intros n. rewrite rounded_size_eq. Z.div_mod_to_equations. lia. Qed.

(* [comment removed for export] *)
Lemma awf_fits : forall L st X b, awf L st X -> In b (x_busy X) -> xb_fits b.
Proof.
  intros L st X b WF Hb. destruct WF as (_ & _ & _ & _ & _ & _ & _ & BUSY & _).
  destruct (BUSY b Hb) as [_ M]. unfold xb_fits.
  pose proof (rz_size_ge16 (xb_n b)) as R. pose proof (rounded_size_ge (xb_n b)) as RS.
  destruct (xb_st b); [| | exact I]; destruct M as (N & FIT & _); (split; [clear -N; lia|]); split; clear -R RS FIT; lia.
Qed.

Lemma shad_mono : forall a b, a <= b -> shad a <= shad b.
Proof. intros a b H. rewrite !shad_div. apply Z.add_le_mono_r. apply Z.div_le_mono; lia. Qed.

Lemma mod16_of_class : forall a s, a mod s = 0 -> s mod 16 = 0 -> 0 < s -> a mod 8 = 0.
Proof.
  intros a s H1 H2 Hs. apply Z.mod_divide in H1; [|lia]. apply Z.mod_divide in H2; [|lia]. apply Z.mod_divide; [lia|].
  eapply Z.divide_trans; [| exact H1]. eapply Z.divide_trans; [| exact H2]. exists 2. reflexivity.
Qed.

End CANSEC2.
(* [comment removed for export] *)
