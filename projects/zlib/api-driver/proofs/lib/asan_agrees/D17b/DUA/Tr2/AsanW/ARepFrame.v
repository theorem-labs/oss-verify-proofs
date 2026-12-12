(*                      (claim                                   ;                C3; api r2         , ASan pin         ,
   lps         ): D17b/DUA/Tr2/AsanW/ARepFrame.v = the r2 port of         D17b/AsanW/ARepFrame.v (replay 0), 11-15 names
   kept.               +             ; by hand, the footprint cells in EXACTLY ARep's forms (781f70bd), so the frame
   lemmas match ARep's rw_cells: GOT_PGSZ / GOT_CFLAGS / sec_got_lo + 0x80 / a___asan_memcpy_1 /
   a__ZN6__lsan19DisableInThisThreadEv_1 (the .got slots), ATP + 16 (__lsan disable_counter), the RELRO shadow block
   (shadow of configuration_table - 736). shad_div is FrameShA's (   ), imported, not redefined. *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr ITree Nodes Decode Tac InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ABytes. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ACanary. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AsanW Require Import AModelFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ARep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ALayout. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AHeapP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ARepKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import FrameShA.   (* r2 (   ): shad_div *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Shadow.   (* r2: KLOW for the RELRO shadow block, as ARep *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ARepFrame () := KReplay.lz_vm "##H~C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr25AsanW4ARep7arep_rtI47Corelib5Lists7ListDef6Forall00!sG,4Init9Datatypes4prod!sF/7Numbers7BinNums1Z00C9!u$T3Lib5Frame=disjoint_fromC!tW;3fst!sC=sndC>!vUg9ARep!tf$7CANSEC26!s4$s8rt_hullsC46Std!vi+4List:!vf%_invK!vhA1!xLi5ABase8GOT_PGSZK!we?2!sD=8positive!sKI3!uS=list02!uSo:GOT_CFLAGS!tjG1C5!w^&6ZArith6BinInt1Z3add!tgo5ATP88!sxo4ATSD!swo3ATP!svo6al_ctx!xmB1!|%7?!|%,_tail!#3p15Logic3and!#3M[4Step8rw_cells!#6<jImg5asegsI!#53YCells4cell00K!sje1C45stdpp9bitvector;definitions7Z_to_bv!~h>N02!|2=pow!tsf3!sjf4!sjf2!#5g?1!z#V4LibA6Shadow4KLOW!vi=sub!t/dEN!~np4al_tK!}0<!#:3i!#<&+;!}A$_frame!vG<6of_natC!x]_:!t7%size!#Amm8!#Am%3!#?:~mes9rt3!#?;%!vC<shiftr!#6472ex!#C@>list00I!#3=?2bv!#4Lg5!#8i;3nat!}F/!sE7!#AKo?ARELRO_SH_BYTES!t&i7ACanaryApremap_c!s4$_any".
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
(* r2 (   ,                C2 note): shad_div is FrameShA's (D17b/DUA/Tr2/FrameShA, the same statement), imported above;
   not redefined here *)
Lemma shad_add : forall a d, a mod 8 = 0 -> shad (a + d) = shad a + d / 8.
Proof. intros a d H. rewrite !shad_div. Z.div_mod_to_equations. lia. Qed.
Lemma shad_add_shlen : forall a d, a mod 8 = 0 -> shad (a + d) = shad a + shlen d.
Proof. intros. rewrite shlen_div. apply shad_add. assumption. Qed.
(* [comment removed for export] *)
Lemma shad_sep : forall a1 n1 a2, a1 + n1 <= a2 -> a1 mod 8 = 0 -> shad a1 + shlen n1 <= shad a2.
Proof. intros a1 n1 a2 H M. rewrite !shad_div, shlen_div. Z.div_mod_to_equations. lia. Qed.
(* [comment removed for export] *)
Lemma shlen_nonneg : forall a, 0 <= a -> 0 <= shlen a.
Proof. intros. rewrite shlen_div. apply Z.div_pos; lia. Qed.
(* [comment removed for export] *)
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
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma busy_slots_cons : forall b bs X c,
  busy_slots (mkAConc X (b :: bs)) c = (if xb_class b =? c then [xb_slot b] else []) ++ busy_slots (mkAConc X bs) c.
Proof. intros. unfold busy_slots. cbn. destruct (xb_class b =? c); reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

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
(* [comment removed for export] *)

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

(* [comment removed for export] *)

(* [comment removed for export] *)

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
  [(GOT_PGSZ, 8); (GOT_CFLAGS, 48); (AddrA.sec_got_lo + 0x80, 8); (AddrA.a___asan_memcpy_1, 8); (AddrA.a__ZN6__lsan19DisableInThisThreadEv_1, 8); (AddrA.d__ZN14__interception11real_memcpyE, 16);
   ((AddrA.d__ZN6__asanL8instanceE + 0xe20), 13); (AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE, 20); ((AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x2c), 12); ((AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x55), 1); (AddrA.d___asan_shadow_memory_dynamic_address, 8); (AddrA.d__ZN6__asanL17can_poison_memoryE, 1);
   (AddrA.d__ZN6__asanL14tsd_key_initedE, 1); (AddrA.d__ZN6__asanL7tsd_keyE, 4); (AddrA.d__ZN6__asanL11asan_initedE, 2); (AddrA.d__ZN6__asan11kHighMemEndE, 24); (AddrA.d__ZN6__asanL19malloc_context_sizeE, 4); (AddrA.d__ZN11__sanitizerL23allocator_out_of_memoryE, 3);
   (AddrA.d__ZN11__sanitizer14PageSizeCachedE, 8); (AddrA.d__ZN11__sanitizerL7MFHooksE, 16); ((AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x20), 8); ((AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x22), 1); ((AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x78), 8); (ATP88, 8); (ATSD, 8);
   (ATP + 16, 4); (al_ctx L + 8, 4); (al_ctx L + 152, 8)]%Z.

Lemma arep_rt_frame : arep_rt L m -> Forall (fun p => disjoint_from W (fst p) (snd p)) rt_hulls -> arep_rt L m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_ARepFrame ()) [] "#$]Ip%1p%2p%3p%4p'2g0000S10p,1Lp,1mO2g001CS11g001dg002DS12Q12O2S13Q13g002bS14p,1Wg003mQ!sE$f0O3g004J!s5,O3i201ppB0120S15g004g!sL$6OS16Q13Q!s;$6nS17!s]%g007NS18g008cS19g009AS1:Q!s%$g009fS1;O1O1S1<O1S1=O1S1>O4S1?g00:KS1@!s~$!sv,:kS1AQ19Q!sl'!so%<BS1BQ!sr'CO1S1DO1S1EO1O1O4S1FQ!sq4<gS1G!sq2Q1B!s27B!s%1!t%$H!t%$!s$>!t%4!uT$IO1S1JO1S1KO1S1LO1O2S1MQ!um%N!tu2!sj1B!ta'B!tj1:!s%1BQ!ux%OO1S1PO!v1$Q!td'S1R!t{7S1S!tQ&T!tQC!v12!su:U!su&V!uHFB!s21!s5+Q!sy1W!t45X!su$!vr$YO4S1Z!t<4G!va:!uE/!tQ2!vQ&[!t=3!s$/!xK4!yQ5!zN,\!sj82S1]!sm$O!za%^!vHI!u%8!tz@S1_!sr-!s]%!th&`O1S1aO1S1b!tS%c!v_7!se2!s[$dO1S1e!u?'f!sH$D!sj%g!sj=!u&+!tB$hO!v$+i!sE$;!sg%j!v$X!x@2O!uX%kO1S1lO!v=@m!zj&n!tF=!t@5!tO5k!t$5o!s73p!u^/q!u^@!tG+!sk&S1r!sn,s!sn/t!u-@!s\-u!s@$<O1S1vO4S1w!#3uK!td5!vr2S1x!s3/y!s,%z!sx'!z-&{O4S1|!umIxO1S1}O1S1~!t$-20!sU$E!up$21!wxF}O1S22!si/3Q!uu$24!tWIB!v%:!s;%hO1!s$CS25!{d'!u~$O4S26!tJI!tV;!s8%!}6$S27!tMC8!{G%29!tCF:!t11!s%-!t61S2:!t97;Q1YO4S2<!#70E!s+-!ss9=!sY$JO1O2S2>!u;&?!t$6!sP&!sw%=!sg&2S2@!|5-2A!s_@!td+\O1S2BO1S2C!tT%D!sr%E!tN&!#?15=DS2G!sE&H!sE5>VS2I!sE&J!tS5g00?gQ1YO2S2K!zY&L!sM8A7S2Mp,1LO1Q1>O2S2N!sV&O!uR7!sQ+!~45<!w102S2P!tn&Qg00BJS2RQ13O1S2SO3S2TO3S2UO3S2VO3S2WO3S2XO3S2YO3S2ZO3S2[O3S2\O3S2]O3S2^O3S2_O3S2`O3S2aO3S2bO3S2cO3S2dO3S2eO3S2fO3S2gO3S2hO3S2iO3S2jO3S2kO3S2lO3S2mO3S2nf0O5Q15Q1?O1g00BjS2o!ug$5Q1?Q2nf1O5Q11!s9&2nO3Q!#Ek&Q1FQ2m!sg+FO1Q!sb,!sA$!sb1m!sb0NQ2l!sb+N!sb0!sA$!sb1l!sb0TQ2k!sb+T!sb0!sA$!sb1k!sb0VQ2j!sb+V!sb0!sA$!sb1j!sb0ZQ2i!sb+Z!sb0!sA$!sb1i!sb0^Q2h!sb+^!sb0!sA$!sb1h!sb0cQ2g!sb+c!sb0!sA$!sb1g!sb0gQ2f!sb+g!sb0!sA$!sb1f!sb0jQ2e!sb+j!sb0!sA$!sb1e!sb0nQ2d!sb+n!sb0!sA$!sb1d!sb0qQ2c!sb+q!sb0!sA$!sb1c!sb0tQ2b!sb+t!sb0!sA$!sb1b!sb0wQ2a!sb+w!sb0!sA$!sb1a!sb0|Q2`!sb+|!sb0!sA$!sb1`!sb/21Q2_!sb'21!sb/!sA%!sb1_!sb04Q2^!sb+4!sb0!sA$!sb1^!sb06Q2]!sb+6!sb0!sA$!sb1]!sb09Q2\!sb+9!sb0!sA$!sb1\!sb0<Q2[!sb+<!sb0!sA$!sb1[!sb0?Q2Z!sb+?!sb0!sA$!sb1Z!sb0AQ2Y!sb+A!sb0!sA$!sb1Y!sb0FQ2X!sb+!#5B/!sA%!sb1X!sb0HQ2W!sb+H!sb0!sA$!sb1W!sb0JQ2V!sb+J!sb0!sA$!sb1V!sb0LQ2U!sb+L!sb0!sA$!sb1U!sb0OQ2T!sb+O!sb0!sA$!sb1T!sb0QQ2S!sb+Q!sb0!sA$!sb1SO3g00CNS2pg00CiS2qg00DnS2rp,1mQ18Q1@g00F?S2sg00GCS2tg00HGS2ug00HmS2vQ1KO1S2wQ28O2O1Q2RQ2sO1O3S2xO4S2yQ2pQ2qQ!sz'AQ1@Q2sQ2tQ2uQ2wQ2=!s^$!s<21_!s<8m!s<8!#>M1!#H,,!sUD:Q!#Gq-!sU720!uN1!s$,S2zO4S2{!uX2M!t?B!tw,!#UW3!v`3|O4S2}!t-2S!t-7BQ!#Ki$!sh3~O4S30!sh2U!sh4YO2S31!sa032O4S33!sa2X!uS=!#H47!sA2:Q!#\V+S34!uv4!u~/!xTB!t75BQ!sxB!x2-S35O4S36!uU2]!tD2g00IKQ1{!tL'b!sr&!tn+g00IhS37Q!v\$!sc%37!xg:LO1S38O!ur$9O1S3:O1O2S3;!st-JlS3<!sf$v!#_H$3=!#Ij'2O1S3>!wj/?!zH&3@O4S3A!uD2_!s|+L0S3B!yE1!s%s2B!wB<!s$BS3C!xa0!tx/!vM$!sA:9!sA3!wJ/BQ!vu$!}m4S3DO4S3E!vI2f!t/61:Q!wh$!wj$F!tR4g00M4S3GO2S3HO1S3I!sj9!vC,d!ul-!#3Z3S3JO4S3K!tg2iQ3?O4S3L!s>2m!zh5MR!~\23MO4S3N!s`2p!sx&O!s>2s!s>&P!s>2u!uM'I!t%/QO4S3R!sQ2z!sQ'>Q3?O3S3SO4S3T!sL120!u15NVg00O3!{P-!~`0!v~%!#4e&3U!~$1VO3S3WO4S3X!t823!wX62C!#5|33YO4S3Z!sc25!sc'!}E$3=Q3G!}8%[!u\,!s/&[!x93\O4S3]!sw28!uG-F!tO1^O4S3_!sV2;Q3VO4S3`!s>2>!v^2!#9W9!s%AB!sPK2D!}n;!s$J!w22aO4S3b!uI2@!z:&c!s>2E!ua7B!s%~1BQ3C!uKF!s$C!uk2dO4S3e!uS2G!uS32I!s^3fO4S3g!s^2I!s^4!#Xg%!sd3hO4S3i!sd2KQ!}r%j!s>2N!s>&k!s;/P!}a5P7!t;9lO4S3mO2S3nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2S40O2S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48Q!#x}&2m'O2S49fiQ2yQ48!uf${Q47Q49f0!s1&2pQ2}Q46!s:&!s1$2pQ30Q45!s:%!s1%2pQ33Q44!s:&!s1$2pQ36Q43!s:&!s1$2pQ3AQ42!s:&!s1$2pQ3EQ41!s:&!s1$2pQ3KQ40!s:&!s1$2pQ3LQ3~!s:&!s1$2pQ3NQ3}!s:&!s1$2pQ3OQ3|!s:&!s1$2pQ3PQ3{!s:&!s1$2pQ3RQ3z!s:&!s1$2pQ3TQ3y!s:&!s1$2pQ3XQ3x!s:&!s1$2pQ3ZQ3w!s:&!s1$2pQ3]Q3v!s:&!s1$2pQ3_Q3u!s:&!s1$2pQ3`Q3t!s:&!s1$2pQ3bQ3s!s:&!s1$2pQ3cQ3r!s:&!s1$2pQ3eQ3q!s:&!s1$2pQ3gQ3p!s:&!s1$2pQ3iQ3o!s:&!s1$2pQ3jQ3n!s:&!s1$2pQ3kQ3m!s:&kQ3mg00QHS4:!{N'2m'Q18Q2xO!xA$!s</AQ2zO4S4;!s?3MQ2|O4S4<!s?3SQ2~O4S4=!s?3UQ32O4S4>!s?3XQ35O4S4?!s?3]Q3@O4S4@!s?3_Q3DO4S4A!s?3fQ3JO4S4B!s?3!#?'%4C!s?3mQ3MO4S4D!s?3!#>c%4E!s?3!#>d%4F!s?3u!#3F$4G!s?3zQ3SO4S4H!s?220Q3WO4S4I!s?33Q3YO4S4J!s?35Q3\O4S4K!s?38Q3^O4S4L!s?3!#<2%4M!s?3>Q3aO4S4N!s?3!#:%%4O!s?3EQ3dO4S4P!s?3GQ3fO4S4Q!s?3IQ3hO4S4R!s?3!#7&%4S!s?3!#7'%4T!s<0PQ3lO4S4UO2S4VO2S4WO2S4XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`O2S4aO2S4bO2S4cO2S4dO2S4eO2S4fO2S4gO2S4hO2S4iO2S4jO2S4kO2S4lO2S4mO2S4nO2g00QcS4op,1Wp,1m!xO&8Q2xp+01Zp,2MUp,2WMp+02TQ!$0U$Q18g00S?S4pg00S_S4qQ2!#v[$3eO9Q4:Q4;Q4nQ!t#4AQ2zp+01V!t#1R!t#+AQ4pQ4qQ2z!su1<Q4m!su5MQ2|p+01R!su1P!su+M!su'|!su1=Q4l!su5SQ2~p+01N!su1N!su+S!su'~!su1>Q4k!su5UQ32p+01J!su1L!su+U!su&32!su1?Q4j!su5XQ35p+01F!su1J!su+X!su'5!su1@Q4i!su5]Q3@p+01B!su1H!su+]!su'@!su1AQ4h!su5_Q3Df}!sr1F!sr+_!sr'D!sr1BQ4g!sr5fQ3Jfy!sr1D!sr+f!sr'J!sr1CQ4f!sr5iQ3?fu!sr1B!sr+i!sr'?O1O1S4r!su,DQ4e!su5mQ3Mfq!su1@!su+m!su'M!ti1EQ4d!sr5pQ3?fm!sr1>!sr+pQ!t\/FQ4c!sh5sQ3?fi!sh1<!sh+s!sh0GQ4b!sh5uQ3Qfe!sh1:!sh+u!uF'Q!v=%s!su,HQ4a!su5zQ3Sfa!su18!su+z!su'S!v=1IQ4`!sr420Q3Wf]!sr16!sr'20!sr'W!sr1JQ4_!sr53Q3YfY!sr14!sr+3!sr'Y!sr1KQ4^!sr55Q3\fU!sr12!sr+5!sr'\!sr1LQ4]!sr58Q3^fQ!sr10!sr+8!sr'^!sr1MQ4\!sr5;Q3VfM!sr01n!sr+;!sr'V!sr1NQ4[!sr5>Q3afI!sr1l!sr+>!sr'a!sr1OQ4Z!sr5@Q3?fE!sr1j!sr+@!zc0PQ4Y!sh5EQ3dfA!sh1h!sh+E!t\'d!t\1QQ4X!sr5GQ3ff=!sr1f!sr+G!sr'f!sr1RQ4W!sr5IQ3hf9!sr1d!sr+I!sr'h!sr1SQ4V!sr5KQ3Qf5!sr1b!sr+KQ!}2/TQ4U!sh5NQ3Qf1!sh1`!sh+N!sh,!s_3PQ3lf0!s_1^!s_+P!u='l!u=+O4!s$WQ49ei213R28pB0121i223R27!s3$2f1f0O2n20010!s#$12!s/&i231H!sK$3i243R26!s3$4!sX+1!sX3!sS'53R25!s3$5!sSE63R24!s3$6!sSE73R23!s3$7!sS'1!sS<83R22!s3$8!sSE93R21!s3$9!sSE:3R2!s3%:!sSE;3R19!s3$;!sSE<3R1!wm%<!sSE=3R1!x5%=!sSE>3R1!x0%>!sSE?3R1!x0%?!sSE@3R1!x0%@!sSEA3R1!x0%A!sSEB3R1!x0%B!sSEC3R1!x0%C!sSED3R1!s3%D!sSEE2R!x/%E!sREF2R!x-%F!sREG2R!x,%G!sREH2R!x+%H!sREI2R!x'%I!sREJ2R!x&%J!sREK2R!x%%K!sREL2R!x$%L!sREM2R!x#%M!sR=i2N3CLRpB212Ni2O3D26!s3$O!s9'P3D25!s3$P!s9'Q3D24!s3$Q!s9'R3D23!s3$!sr+S3D22!s3$S!s9'T3D21!s3$T!s9'U3D20!s3$U!s9'V3D19!s3$V!s9'W3D18!s3$W!s9'X3D17!s3$X!s9'Y3D1!u4%Y!s9'Z3D1!u4%Z!s9'[3D1!u4%[!s9'\3D1!u4%\!s9']3D1!u4%]!s9'^3D1!u4%^!s9'_3D1!u4%_!s9'`2D!u3%`!s8'a2D!u2%a!s8'b2D!u1%b!s8'c2D!u0%c!s8'd2D!u/%d!s8'e2D!u-%e!s8'f2D!u,%f!s8'g2D!u+%g!s8'h2D!u'%h!s8'i2D!u&%i!s8'j1D!s1$j!yE$Ni2k2RT!s2$ko").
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

Lemma arep_rt2_frame : arep_rt2 m -> disjoint_from W (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x104) 1 -> disjoint_from W (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x90) 8 -> disjoint_from W AddrA.d__ZN14__interception11real_memchrE 8 -> arep_rt2 m'.
Proof. intros (R1 & R2 & R3) D1 D2 D3. split; [xcell|]. split; xcell. Qed.

(* [comment removed for export] *)
Definition rt3_hulls : list (Z * Z) :=
  [(AddrA.d__ZN14__interception13real_vfprintfE, 16); (AddrA.d__ZN14__interception9real_readE, 8); (AddrA.d__ZN14__interception11real_fwriteE, 8); (AddrA.d__ZN14__interception12real_strnlenE, 8); (AddrA.d__ZN14__interception11real_memchrE, 8); ((AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x50), 8); ((AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0xf8), 8);
   (AddrA.d___asan_option_detect_stack_use_after_return, 4); ((AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x60), 1); (AddrA.d__ZN11__sanitizer17current_verbosityE, 4);
   (GOT_PGSZ, 16); (AddrA.d__ZN11__sanitizer22SecondaryAllocatorNameE, 8); (AddrA.d__ZN11__sanitizer14PageSizeCachedE, 8); ((AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0xd8), 8); ((AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0xf0), 8); ((AddrA.d___libc + 0x30), 8);
   (AddrA.d__ZN14__interception11real_strlenE, 8);   (*           fix2: REAL(strlen)'s slot *)
   (Z.shiftr (AddrA.d_configuration_table - 736) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.KLOW, 1024)]%Z.   (* [comment removed for export] *)   (*           fix3: the RELRO page's shadow *)
Lemma arep_rt3_frame : arep_rt3 m -> Forall (fun p => disjoint_from W (fst p) (snd p)) rt3_hulls -> arep_rt3 m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_ARepFrame ()) [] "#$tsp%1p%2p%3p'2g00TgS10p,1mO1g001CS1!s-$dg002DS12Q12O2S13Q13g002bS14p,1Wg003mQ!sE$f0O3g004J!s5,O3i201ppB0120S15g00V;!sL$6OS16Q13Q!s;$6nS17!s]%g008cS18g009AS19Q!s%1g00<BS1:Q1:!s7$!s//!sL+!s8&g009fS1;O1O1S1<O1S1=O1S1>O1!s$,S1?O1S1@O1S1A!s?/!sC%BQ18!tQ1!su&CO1S1DO1S1EO1S1FO4S1Gg00:KS1H!uO$!uG&!sg4!to+AO1S1I!su%J!tC/K!sZ$!t'$LO4S1MQ!sy?:Q!sd1NQ!s\%O!s\C!v]2!u~$P!uw1!sx%Q!sx&RQ!uQB!sr%I!sf3S!sf&T!sf2g00<gS1U!th:!tt2:!t}1!u4/!wZ&VO1S1W!tD'X!u?3!s$1S1Y!u64V!sG-2S1Z!u-&[!un4UQ!sd3!to/;!t0'\!sv1]!sv&^Q!y9E!s|2!v<5=!t1%_O1!s$?S1`!t+$!zm$aO4S1b!uC7!u@;9!s/4!s%%>!tDAO1!uI4!}5$cO1S1dO1S1e!sM$2S1f!sP$;O1O4S1g!zqC:!s{1!ty2!x`4S1h!s73iQ!u}%j!zJ57NS1kQ!~%%l!tXF!s%+!|C8m!x[&nQ!~nH!tw4o!sf&p!z;C!xp'2S1q!sZ&r!zoF9Q!z]3s!sd&t!y8C!u{2!waA!x]$u!uT3v!s71!s$'!t6$e!t]%w!t]&x!#3|E!tN+@!sz5S1y!sp&z!uO5g00Wdg00NV!uY@!#4<:!{7${!t4%|O1!s$=!t+:W!sN2!uS%!#3I'2g00MRO2S1}!#3&9EO!tJ$~O1S20!sk%S21!|\$22g00BJS23Q13O1S24O3S25O3S26O3S27O3S28O3S29O3S2:O3S2;O3S2<O3S2=O3S2>O3S2?O3S2@O3S2AO3S2BO3S2CO3S2DO3S2Ef0O5Q15Q1GO1g00BjS2F!w'$5Q1GQ2Ef1O5Q11!s9&2EO3Q!#>8&Q1MQ2D!sg+MO1Q!sb,!sA$!sb1D!sb0OQ2C!sb+O!sb0!sA$!sb1C!sb0RQ2B!sb+R!sb0!sA$!sb1B!sb0TQ2A!sb+T!sb0!sA$!sb1A!sb0[Q2@!sb+[!sb0!sA$!sb1@!sb0^Q2?!sb+^!sb0!sA$!sb1?!sb0bQ2>!sb+b!sb0!sA$!sb1>!sb0gQ2=!sb+g!sb0!sA$!sb1=!sb0jQ2<!sb+j!sb0!sA$!sb1<!sb0lQ2;!sb+l!sb0!sA$!sb1;!sb0nQ2:!sb+n!sb0!sA$!sb1:!sb0pQ29!sb+p!sb0!sA$!sb19!sb0rQ28!sb+r!sb0!sA$!sb18!sb0tQ27!sb+t!sb0!sA$!sb17!sb0xQ26!sb+x!sb0!sA$!sb16!sb0zQ25!sb+z!sb0!sA$!sb15!sb/22Q24!sb'22!sb/!sA%!sb14O3g00CNS2Gg00CiS2Hg00DnS2Ip,1mQ1BQ1Hg00F?S2Jg00GCS2Kg00HGS2Lg00HmS2MQ!#5C$N!#5g9:!s/:uO1S2OO1!s$>2O1Q1HQ2JQ2KQ2LQ!t26!#8V4!tM2!#8Z$2PO1S2Q!t:B23Q2JO1O3O3S2RO4S2SQ2GQ2HQ!v-'K!t^=!#<l@9Q!#:,@!tN1S2TO4S2U!tL2N!v+@!tO5!s8-!w0F!tL-VO4S2W!tL2Q!wRF!uo/!s/-2!#Bo%S2X!tOIYO4S2Z!tO2S!uuC!tR5!tL%!xfLS2[O4S2\!tG2Z!upC!s%X2!tO$S2]!tl>!s$3!t|2^O4S2_!t|2]!t|7:!tU:!s>~!s>B!#AT&!s$,S2`!s95a!s93!s$X!vV2bO4S2c!vV2`!vV%g00L0S2d!v[-;!sh5eO4S2f!sh2f!sh+Jl!se$M!#V3$2g!sm;hO4S2i!sm2i!x/'!tR&g00M4!s`3jO4S2k!s`2k!xi4o!#6C7m!#5E4lO4S2m!sv2m!s`4!#K?F~!wK9!zF'!#3#6!}h21C!si9!s$&2!v'3nO4S2o!u32o!{n6!|{$!sc2pO4S2q!sc2q!~QO!{K;9Q!z}J!t`2rO4S2s!t`2s!#43w!s%B!uP>`!uNF!s$U!v$2tO4S2uQ2Gg00XDS2vg00X^g00Y>Q2gO1O1S2wQ2w!vG/8!u9:!s/+!#RI9S2x!}v+YaS2yg00ZeS2zQ!s%7g00[D!si5{f0O2!u8/|O4i212cbpB0121O2S2}!xH2wQ!zB%~!s>2y!#?S?!|F59Q!#<MI30O4S31!t:/}!t:'yQ!ug:!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%u{!#JK9!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$&g00[c!#b}/32O4S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DQ10p,2m'O1fUQ2SQ3DQ2GQ2UQ3C!sA-0!s8&2GQ2WQ3B!sA1!s8$2GQ2ZQ3A!sA1!s8$2GQ2\Q3@!sA1!s8$2GQ2_Q3?!sA1!s8$2GQ2cQ3>!sA1!s8$2GQ2fQ3=!sA1!s8$2GQ2iQ3<!sA1!s8$2GQ2kQ3;!sA1!s8$2GQ2mQ3:!sA1!s8$2GQ2oQ39!sA1!s8$2GQ2qQ38!sA1!s8$2GQ2sQ37!sA1!s8$2GQ2uQ36!sA1!s8$2GQ2}Q35!sA1!s8$2GQ2~Q34!sA1!s8$2GQ31Q33!sA0!s8$g00QHS3E!#gj&2m'Q1BQ2RO!s\$!s</KQ2TO4S3F!s?3NQ2VO4S3G!s?3QQ2YO4S3H!s?3SQ2[O4S3I!s?3ZQ2^O4S3J!s?3]Q2bO4S3K!s?3`Q2eO4S3L!s?3fQ2hO4S3M!s?3iQ2jO4S3N!s?3kQ2lO4S3O!s?3mQ2nO4S3P!s?3o!#l`$3Q!s?3qQ2rO4S3R!s?3sQ2tO4S3!$,g$vQ!#o\/2m'Q2xQ2|O4!#m|'3T!si3!#m}%3U!s?3yQ!#m#$V!s<0}Q!~{%WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_O2S3`O2S3aO2S3bO2S3cO2S3dO2S3eO2S3fO2S3gO2g00QcS3hp,1Wp,1m!t@&BQ2Rfup,2MUp,2WMp+01\Q!$W=$Q1Bg00S?S3ig00S_S3jQ2RO1O1O3eO9Q3EQ3FQ3gQ!s|4KQ2Tfq!s|1Z!s|+KQ3iQ3jQ2T!sr1GQ3f!sr5NQ2Vfm!sr1X!sr+N!sr'V!sr1HQ3e!sr5QQ2Yfi!sr1V!sr+Q!sr'Y!sr1IQ3d!sr5SQ2[fe!sr1T!sr+S!sr'[!sr1JQ3c!sr5ZQ2^fa!sr1R!sr+Z!sr'^!sr1KQ3b!sr5]Q2bf]!sr1P!sr+]!sr'b!sr1LQ3a!sr5`Q2efY!sr1N!sr+`!sr'e!sr1MQ3`!sr5fQ2hfU!sr1L!sr+f!sr'h!sr1NQ3_!sr5iQ2jfQ!sr1J!sr+i!sr'j!sr1OQ3^!sr5kQ2lfM!sr1H!sr+k!sr'l!sr1PQ3]!sr5mQ2nfI!sr1F!sr+m!sr'n!sr1QQ3\!sr5oQ2pfE!sr1D!sr+o!sr'pO1O1S3k!su,RQ3[!su5qQ2rfA!su1B!su+q!su'r!ti1SQ3Z!sr5sQ2tf=!sr1@!sr+s!sr't!sr1TQ3Yg00]?!sl$O1!s;$UQ3X!t/5wQ2pf5!t/,f}!t++wQ!ub/VQ3W!se5yQ30f1!se-{!se+y!tk&30!tk-!sf3}Q32f0!sf-y!sf+}!sf'2!sf+O4!s$E!#=c+ei223R19pB0122i233R18!s3$3f1f0O2n21110!s#$12!s/&i241H!sK$4i253R17!s3$5!sX=!sS'63R16!s3$6!sSE73R15!s3$7!sSE83R1!#;A$8!sSE93R13!s3$9!sSE:3R12!s3$:!sSE;3R11!s3$;!sSE<3R1!s3%<!sSE=2R!wl%=!sRE>2R!x3%>!sRE?2R!x,%?!sRE@2R!x+%@!sREA2R!x'%A!sREB2R!x&%B!sREC2R!x%%C!sRED2R!x$%D!sREE2R!x#%E!sR=i2F3CLRpB212Fi2G3D16!s3$G!s9'H3D15!s3$H!s9'I3D14!s3$I!s9'J3D13!s3$J!s9'K3D12!s3$K!s9'L3D11!s3$L!s9'M3D10!s3$M!s9'N2D9!s2$N!s8'O2D8!s2$O!s8'P2D7!s2$P!s8'Q2D!u0%Q!s8'R2D!u/%!uU+S2D!u-%S!s8'T2D!u,%T!s8'U2D!u+%U!s8'V2D!u'%V!s8'W2D!u&%W!s8'X1D!s1$X!w7$Fi2Y2RT!s2$Yo").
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
