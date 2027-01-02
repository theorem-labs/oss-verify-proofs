(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* RETARGET (         ,            ):                (symbol rows: every 11-15 object + offset -> the same AU object +
   offset; .got slots by            ) and by hand: rt_hulls' two .got slots retarget_r1 left -> sec_got_lo + 0x80 /
   + 0xcb8 (as ARep); rt3_hulls' RELRO shadow (an 11-15 literal) -> ASHOFF + AddrAU.seg2_lo / 8 (as AU ABase);
   Lib.AddrEval imported for addr!.
   SPEED (    , statements unchanged): arep_rt_frame and arep_rt3_frame close their 28 / 19 cells in four sentences
   each instead of one (2.12 / 2.23 s u at load 220). *)
(* reloc17b f82f880fd118f8d93ed82daefc3e0767 *)
(* reloc14 32824ffbacbc12a01de11d4a48062a77 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* RETARGET (         ): addr! for the AU symbol + offset forms, as AU ABase / AImg *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr ITree Nodes Decode Tac InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABytes. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ACanary. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import AModelFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ALayout. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AHeapP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ARepFrame () := KReplay.lz_vm "##EOC<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr25AsanW4ARep7arep_rtI47Corelib5Lists7ListDef6Forall00!sG,4Init9Datatypes4prod!sF/7Numbers7BinNums1Z00C9!u/Z3Lib5Frame=disjoint_fromC!t];3fst!sC=sndC>!vbn9ARep!tm$7CANSEC26!s4$s8rt_hullsC46Std!vv+4List:!vs%_invK!vuA1K!vu?2!sD=8positive!sKI1!sKG3!t{=list02!z]p5ABase5ATP88!t#v4ATSDC5!wc&6ZArith6BinInt1Z3add!tCv6al_ctx!vfB1!yJ7?!yJ,_tail!}F25Logic3and!|{b4Step8rw_cells!#3wqImg5asegsI!~n`Cells4cell00K!spk1C45stdpp9bitvector;definitions7Z_to_bv!}G>N02!yg=pow!tyl3!spl4!spl2!#4X?1!}xwal_tK!{m<!tAq!#87+;!|#$_frame!x]<6of_natC!v|e:!t=%size!#><t8!#><%3!#;[~!#;[+9rt3!#;\$!#4l72ex!#?N>list00I!}\@2bv!~qn5!#7O;3nat!{Y/!sE7!{Zw?ARELRO_SH_BYTES!t1p7ACanaryApremap_c!s4$_any".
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
  [((addr! (AddrAU.sec_got_lo + 0x40)), 8); ((addr! (AddrAU.sec_got_lo + 0x50)), 48); ((addr! (AddrAU.sec_got_lo + 0x80)), 8); ((addr! (AddrAU.sec_got_lo + 0xbc8)), 8); ((addr! (AddrAU.sec_got_lo + 0xcb8)), 8); (AddrAU.d__ZN14__interception11real_memcpyE, 16);
   ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0xe20)), 13); (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE, 20); ((addr! (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x2c)), 12); ((addr! (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x55)), 1); (AddrAU.d___asan_shadow_memory_dynamic_address, 8); (AddrAU.d__ZN6__asanL17can_poison_memoryE, 1);
   (AddrAU.d__ZN6__asanL14tsd_key_initedE, 1); (AddrAU.d__ZN6__asanL7tsd_keyE, 4); (AddrAU.d__ZN6__asanL11asan_initedE, 2); (AddrAU.d__ZN6__asan11kHighMemEndE, 24); (AddrAU.d__ZN6__asanL19malloc_context_sizeE, 4); (AddrAU.d__ZN11__sanitizerL23allocator_out_of_memoryE, 3);
   (AddrAU.d__ZN11__sanitizer14PageSizeCachedE, 8); (AddrAU.d__ZN11__sanitizerL7MFHooksE, 16); ((addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x20)), 8); ((addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x22)), 1); ((addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x78)), 8); (ATP88, 8); (ATSD, 8);
   ((addr! (AddrAU.d_builtin_tls + 0xd8)), 4); (al_ctx L + 8, 4); (al_ctx L + 152, 8)]%Z.

Lemma arep_rt_frame : arep_rt L m -> Forall (fun p => disjoint_from W (fst p) (snd p)) rt_hulls -> arep_rt L m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_ARepFrame ()) [] "#$_fp%1p%2p%3p%4p'2g0000S10p,1Lp,1mO2g001JS11g001kg002KS12Q12O2S13Q13g002iS14p,1Wg004:Q!sE$f0O3g004W!s5,O3i201ppB0120S15g0054!sL$6cS16Q13Q!s;$7BS17!s]%g007bS18g008@S19Q!s%'g008eS1:Q!s%,9!s%:!sA%:g009JS1;O1O1S1<O1S1=O1!s4%>O1S1?!s4'@!s/%!s$1S1AQ18!s}-!so&BO1S1CO1S1DO4S1Eg009oS1F!uD$!u<&!s_1!tm5!t?&S1G!tB3H!sa1!u+$IO1S1JO1S1KO1O4S1LQ!t=B!v>%!t'4MQ!u&%N!sf@!w%8!s5%!vP+O!t%1!s='P!t/&Q!t/C9!t/-:Q!su;R!su&S!t~F!s~2!s%+>!s{3T!s73U!su'!xC$VO1S1WO4S1X!vDL!tM/!wM2!z0$S1Y!t?/Z!tP1!s='[!t/$=!xQ%\!tKI!s5+ZO1S1]O1S1^!t$5_!sd-!s[%!{2&`O1S1aO1S1b!tE%c!tE=:!tK1!t56d!sT$I!sp%e!sp7!xh2!sv+]!ss3O1S1f!sY$;!su%g!v-R!y$2YO1S1hO1S1i!t95!tA,j!z/&k!u}@!t95!s5+!t+0S1l!t/3m!uJ/nQ!#3<D:Q!sk'S1o!sn,p!sn/q!t|@!s\-r!s@$BO1S1sO4S1t!|fI!ta5:Q1h!uQ3u!s3/v!s,%w!sx'!z-&xO4S1y!umIuO1S1zO1S1{!t$/|!sU$J!up%}!wnF!si$~!si-20Q!uu$21!tWI!yg2!xi5aO1!s$ES2!{i+!v'$O4S23!tOI:!tO1!tg2!s+%`O1S24!t7%5O!tZD6!{O%27!tPF!t\5!s5-!t;3S28O1S29!tA5:Q1WO4S2;!#8jE!t++!ss$<!sm/!#=Y&2>!u9&?!sv::Q!sR,@!|=-2A!w<K!tG/!sp'B!tD&C!sk2g00:OS2D!sE&E!sE5;hS2F!sE&G!z8L!t`1!s53K!to3!s$7S2H!{W&I!td5=@S2Jg00=]S2Kp,1LO1Q1DO2S2L!s[&M!tz32JQ!sQ,!#374B!tL02S2N!uk&Og00?7S2PQ13O1S2QO3S2RO3S2SO3S2TO3S2UO3S2VO3S2WO3S2XO3S2YO3S2ZO3S2[O3S2\O3S2]O3S2^O3S2_O3S2`O3S2aO3S2bO3S2cO3S2dO3S2eO3S2fO3S2gO3S2hO3S2iO3S2jO3S2kO3S2lf0O5Q15Q1EO1g00?WS2m!ug$5Q1EQ2lf1O5Q11!s9&2lO3Q!#F:&Q1LQ2k!sg+LO1Q!sb,!sA$!sb1k!sb0NQ2j!sb+N!sb0!sA$!sb1j!sb0QQ2i!sb+Q!sb0!sA$!sb1i!sb0SQ2h!sb+S!sb0!sA$!sb1h!sb0XQ2g!sb+X!sb0!sA$!sb1g!sb0\Q2f!sb+\!sb0!sA$!sb1f!sb0cQ2e!sb+c!sb0!sA$!sb1e!sb0eQ2d!sb+e!sb0!sA$!sb1d!sb0gQ2c!sb+g!sb0!sA$!sb1c!sb0kQ2b!sb+k!sb0!sA$!sb1b!sb0nQ2a!sb+n!sb0!sA$!sb1a!sb0qQ2`!sb+q!sb0!sA$!sb1`!sb0tQ2_!sb+t!sb0!sA$!sb1_!sb0yQ2^!sb+y!sb0!sA$!sb1^!sb0}Q2]!sb+}!sb0!sA$!sb1]!sb/21Q2\!sb'21!sb/!sA%!sb1\!sb03Q2[!sb+3!sb0!sA$!sb1[!sb07Q2Z!sb+7!sb0!sA$!sb1Z!sb0;Q2Y!sb+;!sb0!sA$!sb1Y!sb0?Q2X!sb+?!sb0!sA$!sb1X!sb0AQ2W!sb+A!sb0!sA$!sb1W!sb0CQ2V!sb+C!sb0!sA$!sb1V!sb0EQ2U!sb+E!sb0!sA$!sb1U!sb0GQ2T!sb+G!sb0!sA$!sb1T!sb0IQ2S!sb+I!sb0!sA$!sb1S!sb0MQ2R!sb+M!sb0!sA$!sb1R!sb0OQ2Q!sb+O!sb0!sA$!sb1QO3g00@;S2ng00@VS2og00AaS2pp,1mQ1AQ1Fg00C9S2qg00DCS2rg00EMS2sg00F3S2t!#<u&V!#>3$uO1S2vQ26O2O1Q2PQ2qO1O3S2wO4S2xQ2nQ2oQ!t/'HQ1FQ2qQ2rQ2sQ2v!#Bt6!#AK$!#Ca3!t-$!sd3_!s<8j!s<8!t82{!t%B!#Aa1~!sUB|!uv1!s$,S2yO4S2z!v$2M!t?C!tt%T!u{6!w'-{O4S2|!t%2P!t%7:Q!#MD$!sh3}O4S2~!sh2R!sh4WO2S30!sa031O4S32!sa2U!w>C!#K,7!s2/:!#U3$!s$&S33!uy2!v'1!t<<:!t<::Q!sxB!x2-S34O4S35!uZ2[!tD2g00FQQ1x!tL'b!sr&!tn+g00FnS36Q!va$!sc%36!xg<2uO!up$7!s,%8O1S39O1O2S3:!sy-H8S3;!sk$t!#\D$3<!#KG'2O1S3=!wt/>!zM&3?O4S3@!uI2_!s|+IBS3A!yO1!s%}!#QZ$1S3B!wY;S3C!sA;!sI,D!x{0!u5/!vb$!sA:8!sA3!wd/AQ!w2$!~/4S3EO4S3F!v^2d!t/619Q!w}$!x#$G!tR4g00JLS3HO2S3IO1S3J!sj9!vL+!#T#$!s$&!#3t3S3KO4S3L!tg2fQ3>O4S3M!s>2j!}^@!s%F!w^E!#3q13NO4S3O!tV2m!tn&P!s>2p!s>&Q!s>2r!vC'J!t%/RO4S3S!sQ2w!sQ'=Q3>O3S3TO4S3U!sL2|!v#7!{'O!z<$!s$>S3V!#4Z2!x^%W!tn'W!#3z0XO3S3YO4S3Z!tz120!y|:BO1S3[!w85\O4S3]!sk22!sk';Q2sQ3<Q3H!#35$^!vN,!s/&^!yy3_O4S3`!sw26!uO-G!tO1aO4S3b!sV2:Q3XO4S3c!s>2>!zQc1!#Wv4!s%C!vT$!s$c!w<2dO4S3e!uS2@!{6&f!s>2B!z=c!s%%!yz$!s$E!tx2gO4S3h!t`2D!t`32F!s^3iO4S3j!s^2F!s^4!#Z]%!sd3kO4S3l!sd2HQ!}{%m!s>2L!s>&!s;0N!t92g00Jj!t;9oO4S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2S40O2S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48O2S49O2S4:O2S4;Q!#{B&2m'O2S4<fiQ2xQ4;!uf$zQ4:Q4<f0!s1&2nQ2|Q49!s:&!s1$2nQ2~Q48!s:&!s1$2nQ32Q47!s:%!s1%2nQ35Q46!s:&!s1$2nQ3@Q45!s:&!s1$2nQ3FQ44!s:&!s1$2nQ3LQ43!s:&!s1$2nQ3MQ42!s:&!s1$2nQ3OQ41!s:&!s1$2nQ3PQ40!s:&!s1$2nQ3QQ3~!s:&!s1$2nQ3SQ3}!s:&!s1$2nQ3UQ3|!s:&!s1$2nQ3ZQ3{!s:&!s1$2nQ3]Q3z!s:&!s1$2nQ3`Q3y!s:&!s1$2nQ3bQ3x!s:&!s1$2nQ3cQ3w!s:&!s1$2nQ3eQ3v!s:&!s1$2nQ3fQ3u!s:&!s1$2nQ3hQ3t!s:&!s1$2nQ3jQ3s!s:&!s1$2nQ3lQ3r!s:&!s1$2nQ3mQ3q!s:&!s1$2nQ3nQ3p!s:&nQ3pg00LBS4=!{N'2m'Q1AQ2wO!w]$!s</HQ2yO4S4>!s?3MQ2{O4S4?!s?3PQ2}O4S4@!s?3RQ31O4S4A!s?3UQ34O4S4B!s?3[Q3?O4S4C!s?3_Q3EO4S4D!s?3dQ3KO4S4E!s?3!#@&%4F!s?3jQ3NO4S4G!s?3!#>l%4H!s?3!#>m%4I!s?3r!#3F$4J!s?3wQ3TO4S4K!s?3|Q3YO4S4L!s?220Q3\O4S4M!s?32Q3_O4S4N!s?36Q3aO4S4O!s?3!#;I%4P!s?3>Q3dO4S4Q!s?3!#96%4R!s?3BQ3gO4S4S!s?3DQ3iO4S4T!s?3FQ3kO4S4U!s?3!#7&%4V!s?3!#7'%4W!s<0NQ3oO4S4XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`O2S4aO2S4bO2S4cO2S4dO2S4eO2S4fO2S4gO2S4hO2S4iO2S4jO2S4kO2S4lO2S4mO2S4nO2S4oO2S4pO2S4qO2g00L]S4rp,1Wp,1m!x6&AQ2wp+01Zp,2MUp,2WMp+02TQ!$2r$Q1Ag00N@S4sg00N`S4tQ2wO1O1O3eO9Q4=Q4>Q4qQ!t#4HQ2yp+01V!t#1R!t#+HQ4sQ4tQ2y!su1?Q4p!su5MQ2{p+01R!su1P!su+M!su'{!su1@Q4o!su5PQ2}p+01N!su1N!su+P!su'}!su1AQ4n!su5RQ31p+01J!su1L!su+R!su&31!su1BQ4m!su5UQ34p+01F!su1J!su+U!su'4!su1CQ4l!su5[Q3?p+01B!su1H!su+[!su'?!su1DQ4k!su5_Q3Ef}!sr1F!sr+_!sr'E!sr1EQ4j!sr5dQ3Kfy!sr1D!sr+d!sr'K!sr1FQ4i!sr5fQ3>fu!sr1B!sr+f!sr'>O1O1S4u!su,GQ4h!su5jQ3Nfq!su1@!su+j!su'N!ti1HQ4g!sr5mQ3>fm!sr1>!sr+mQ!t\/IQ4f!sh5pQ3>fi!sh1<!sh+p!sh0JQ4e!sh5rQ3Rfe!sh1:!sh+r!uF'R!v=%v!su,KQ4d!su5wQ3Tfa!su18!su+w!su'T!v=1LQ4c!sr5|Q3Yf]!sr16!sr+|!sr'Y!sr1MQ4b!sr420Q3\fY!sr14!sr'20!sr'\!sr1NQ4a!sr52Q3_fU!sr12!sr+2!sr'_!sr1OQ4`!sr56Q3afQ!sr10!sr+6!sr'a!sr1PQ4_!sr5:Q3XfM!sr01n!sr+:!sr'X!sr1QQ4^!sr5>Q3dfI!sr1l!sr+>!sr'd!sr1RQ4]!sr5@Q3>fE!sr1j!sr+@!zc0SQ4\!sh5BQ3gfA!sh1h!sh+B!t\'g!t\1TQ4[!sr5DQ3if=!sr1f!sr+D!sr'i!sr1UQ4Z!sr5FQ3kf9!sr1d!sr+F!sr'k!sr1VQ4Y!sr5HQ3Rf5!sr1b!sr+HQ!}2/WQ4X!sh5LQ3Rf1!sh1`!sh+L!sh,!s_3NQ3of0!s_1^!s_+N!u='o!u=+O4!s$WQ4<ei213R28pB0121i223R27!s3$2f1f0O2n20010!s#$12!s/&i231H!sK$3i243R26!s3$4!sX'11!sX3!sS'53R25!s3$5!t,+!sS<63R24!s3$6!sSE73R23!s3$7!tUE83R22!s3$8!sSE93R21!s3$9!sSE:3R2!s3%:!sSE;3R19!s3$;!sSE<3R1!wm%<!sSE=3R1!x5%=!sSE>3R1!x0%>!sSE?3R1!x0%?!sSE@3R1!x0%@!sSEA3R1!x0%A!sSEB3R1!x0%B!sSEC3R1!x0%C!sSED3R1!s3%D!sSEE2R!x/%E!sREF2R!x-%F!sREG2R!x,%G!sREH2R!x+%H!sREI2R!x'%I!sREJ2R!x&%J!sREK2R!x%%K!sREL2R!x$%L!sREM2R!x#%M!sR=i2N3CLRpB212Ni2O3D26!s3$O!s9'P3D25!s3$P!s9'Q3D24!s3$Q!s9'R3D23!s3$!sr+S3D22!s3$S!s9'T3D21!s3$T!s9'U3D20!s3$U!s9'V3D19!s3$V!s9'W3D18!s3$W!s9'X3D17!s3$X!s9'Y3D1!u4%Y!s9'Z3D1!u4%Z!s9'[3D1!u4%[!s9'\3D1!u4%\!s9']3D1!u4%]!s9'^3D1!u4%^!s9'_3D1!u4%_!s9'`2D!u3%`!s8'a2D!u2%a!s8'b2D!u1%b!s8'c2D!u0%c!s8'd2D!u/%d!s8'e2D!u-%e!s8'f2D!u,%f!s8'g2D!u+%g!s8'h2D!u'%h!s8'i2D!u&%i!s8'j1D!s1$j!yE$Ni2k2RT!s2$ko").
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

Lemma arep_rt2_frame : arep_rt2 m -> disjoint_from W (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x104)) 1 -> disjoint_from W (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x90)) 8 -> disjoint_from W AddrAU.d__ZN14__interception11real_memchrE 8 -> arep_rt2 m'.
Proof. intros (R1 & R2 & R3) D1 D2 D3. split; [xcell|]. split; xcell. Qed.

(* [comment removed for export] *)
Definition rt3_hulls : list (Z * Z) :=
  [(AddrAU.d__ZN14__interception13real_vfprintfE, 16); (AddrAU.d__ZN14__interception9real_readE, 8); (AddrAU.d__ZN14__interception11real_fwriteE, 8); (AddrAU.d__ZN14__interception12real_strnlenE, 8); (AddrAU.d__ZN14__interception11real_memchrE, 8); ((addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x50)), 8); ((addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0xf8)), 8);
   (AddrAU.d___asan_option_detect_stack_use_after_return, 4); ((addr! (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x60)), 1); (AddrAU.d__ZN11__sanitizer17current_verbosityE, 4);
   ((addr! (AddrAU.sec_got_lo + 0x40)), 16); (AddrAU.d__ZN11__sanitizer22SecondaryAllocatorNameE, 8); (AddrAU.d__ZN11__sanitizer14PageSizeCachedE, 8); ((addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0xd8)), 8); ((addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0xf0)), 8); ((addr! (AddrAU.d___libc + 0x30)), 8);
   (AddrAU.d__ZN14__interception11real_strlenE, 8);   (*           fix2: REAL(strlen)'s slot *)
   ((addr! (ASHOFF + AddrAU.seg2_lo / 8)), 1024)]%Z.   (* [comment removed for export] *)   (*           fix3: the RELRO page's shadow *)
Lemma arep_rt3_frame : arep_rt3 m -> Forall (fun p => disjoint_from W (fst p) (snd p)) rt3_hulls -> arep_rt3 m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_ARepFrame ()) [] "#$s@p%1p%2p%3p'2g00OnS10p,1mO1g001JS1!s-$kg002KS12Q12O2S13Q13g002iS14p,1Wg004:Q!sE$f0O3g004W!s5,O3i201ppB0120S15g00QI!sL$6cS16Q13Q!s;$7BS17!s]%g007bS18g008@S19Q!s%-g008eS1:Q1:!s:':!s%-9!s;-9Q1:g009JS1;O1O1S1<O1S1=O1!s4%>!s/%O1S1?!s,%@O1S1A!s='!sC'BQ18!tQ/Q!su'CO1S1DO1S1EO1S1FO4S1Gg009oS1H!uO$!uG&!sg4!s%%!t8$S1I!t;/J!sR$!s{$KO4S1LQ!sq?:Q!sd1MQ!s\%N!s\C9!s51?O1S1O!uo1!sx%P!sx&QQ!uIB!wF+!vc$R!sn3S!sn&T!thC!sn+:!s}1!t42!s/+;!t4/U!tC1V!tT1!s='W!tZ&XQ!wmE!t?/!su&S1Y!sx3Z!sx&[Q!xgH:!t%4!s+/!z_$S1\O1!s$?S1]!t+$!zC$^O4S1_!vyF!w,5!s%+!t>D`!sw$;O1O4S1a!t;I!x?5!s/+U!t27b!s73cQ!uS%d!z>I!uM59Q!~G,!s$7S1eQ!}q%f!v^O!|;8g!xu&h!yoI!uc4i!sf&j!y]IYO1S1k!si1l!si&m!uCF!sa2n!sa&o!w1F!xR;9!s87<O1S1p!t3%qO!uj2r!s71!s?,s!t]&t!t]I!#3x3u!sf&v!vkI!u35:!t24!s%>E!tC%wO1S1x!tQ'y!s,%z!s,%{O1!s$ES1|!to$y!|u%}g00?7S1~Q13O1S20O3S21O3S22O3S23O3S24O3S25O3S26O3S27O3S28O3S29O3S2:O3S2;O3S2<O3S2=O3S2>O3S2?O3S2@O3S2Af0O5Q15Q1GO1g00?WS2B!vQ$5Q1GQ2Af1O5Q11!s9&2AO3Q!#=P&Q1LQ2@!sg+LO1Q!sb,!sA$!sb1@!sb0NQ2?!sb+N!sb0!sA$!sb1?!sb0QQ2>!sb+Q!sb0!sA$!sb1>!sb0TQ2=!sb+T!sb0!sA$!sb1=!sb0XQ2<!sb+X!sb0!sA$!sb1<!sb0[Q2;!sb+[!sb0!sA$!sb1;!sb0_Q2:!sb+_!sb0!sA$!sb1:!sb0aQ29!sb+a!sb0!sA$!sb19!sb0dQ28!sb+d!sb0!sA$!sb18!sb0fQ27!sb+f!sb0!sA$!sb17!sb0hQ26!sb+h!sb0!sA$!sb16!sb0jQ25!sb+j!sb0!sA$!sb15!sb0mQ24!sb+m!sb0!sA$!sb14!sb0oQ23!sb+o!sb0!sA$!sb13!sb0tQ22!sb+t!sb0!sA$!sb12!sb0vQ21!sb+v!sb0!sA$!sb11!sb0}Q20!sb+}!sb0!sA$!sb1!#IW$@;S2Cg00@VS2Dg00AaS2Ep,1mQ1BQ1Hg00C9S2Fg00DCS2Gg00EMS2Hg00F3S2IQ1wO1S2J!#71,:!s+1!#<\1!s2%qO1O1S2K!#6>=2O1Q1HQ2FQ2GQ2HQ!t26!t/2:!sA1!s2%pO1S2LO1S2MO1S2N!t@>!tB&~Q2FO1O3O3S2OO4S2PQ2CQ2DQ!v6'J!tf=9!ul7!v52:Q2L!tT@!tX4S2QO4S2R!tV2M!v>@:!tG6!s2%!w=E!tG,SO4S2T!tG2P!w_F!uq;NO1S2U!tOMVO4S2W!tO2S!upC!wH89Q2UO1S2X!tJKYO4S2Z!tJ2W!xlC!s%M!#?,G!te5[O4S2\!te2Z!te7:!tG:!s>~!s>Cx!uT3S2]!s95^!s93!s$X!vV2_O4S2`!vV2]!vV%g00IBS2a!v[-;!sh5bO4S2c!sh2`!sh+H8!se$I!#UL$2d!sm;eO4S2f!sm2c!x/'!tR&g00JL!s`3gO4S2h!s`2e!xi4i!#6<7g!#564iO4S2j!sv2g!ya=!|c2!#6y,2M!wMKkO4S2l!tB2i!tB7z!sc5mO4S2n!sc2l!}IO!zZ;9Q!z4J!t`2oO4S2p!t`2n!#3'l!s%M!uP>]!uNF!s$U!v$2qO4S2rQ2Cg00S9S2sg00SSg00T3Q2dO!~7$tQ2t!vG/!#QF:!s8+!#Pc:2u!},+TVS2vg00U`S2wQ!s%7g00V?!si5xf0O2!u8/yO4i212cbpB0121O2S2z!xH2sQ!zB%{!s>2u!x`@:!s/-!s%-!#:%L|O4S2}!t?/|!t?'vQ!ul:!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%ux!#JM;!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$$g00V^!#c&0~O4S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AQ10p,2m'O1fUQ2PQ3AQ2CQ2RQ3@!sA-0!s8&2CQ2TQ3?!sA1!s8$2CQ2WQ3>!sA1!s8$2CQ2ZQ3=!sA1!s8$2CQ2\Q3<!sA1!s8$2CQ2`Q3;!sA1!s8$2CQ2cQ3:!sA1!s8$2CQ2fQ39!sA1!s8$2CQ2hQ38!sA1!s8$2CQ2jQ37!sA1!s8$2CQ2lQ36!sA1!s8$2CQ2nQ35!sA1!s8$2CQ2pQ34!sA1!s8$2CQ2rQ33!sA1!s8$2CQ2zQ32!sA1!s8$2CQ2{Q31!sA1!s8$2CQ2}Q30!sA1}Q30g00LBS3B!#gj&2m'Q1BQ2OO!tU%!s<-JQ2QO4S3C!s?3MQ2SO4S3D!s?3PQ2VO4S3E!s?3SQ2YO4S3F!s?3WQ2[O4S3G!s?3ZQ2_O4S3H!s?3]Q2bO4S3I!s?3`Q2eO4S3J!s?3cQ2gO4S3K!s?3eQ2iO4S3L!s?3gQ2kO4S3M!s?3i!#le$3N!s?3lQ2oO4S3O!s?3nQ2qO4S3!$+l$sQ!#oa/2m'Q2uQ2yO4!#n%'3Q!si3!#n&%3R!s?3uQ2|O4S3S!s<0|Q!~{%TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_O2S3`O2S3aO2S3bO2S3cO2S3dO2g00L]S3ep,1Wp,1m!t@&BQ2Ofup,2MUp,2WMp+01\Q!$Ub$Q1Bg00N@S3fg00N`S3gQ2!$GR$3eO9Q3BQ3CQ3dQ!s|4JQ2Qfq!s|1Z!s|+JQ3fQ3gQ2Q!sr1DQ3c!sr5MQ2Sfm!sr1X!sr+M!sr'S!sr1EQ3b!sr5PQ2Vfi!sr1V!sr+P!sr'V!sr1FQ3a!sr5SQ2Yfe!sr1T!sr+S!sr'Y!sr1GQ3`!sr5WQ2[fa!sr1R!sr+W!sr'[!sr1HQ3_!sr5ZQ2_f]!sr1P!sr+Z!sr'_!sr1IQ3^!sr5]Q2bfY!sr1N!sr+]!sr'b!sr1JQ3]!sr5`Q2efU!sr1L!sr+`!sr'e!sr1KQ3\!sr5cQ2gfQ!sr1J!sr+c!sr'g!sr1LQ3[!sr5eQ2ifM!sr1H!sr+e!sr'i!sr1MQ3Z!sr5gQ2kfI!sr1F!sr+g!sr'k!sr1NQ3Y!sr5iQ2mfE!sr1D!sr+i!sr'mO1O1S3h!su,OQ3X!su5lQ2ofA!su1B!su+l!su'o!ti1PQ3W!sr5nQ2qf=!sr1@!sr+n!sr'q!sr1QQ3Vg00XA!sl$O1!s;$RQ3U!t/5sQ2mf5!t/,f}!t++sQ!ub/SQ3T!se5uQ2|f1!se-{!se+u!tk'|!tk-!sf3|Q2~f0!sf-y!sf+|!sf'~!sf+O4!s$E!#=c+ei223R19pB0122i233R18!s3$3f1f0O2n21110!s#$12!s/&i241H!sK$4i253R17!s3$5!sX=!sS'63R16!s3$6!sSE73R15!s3$7!sSE83R1!#;A$8!sSE93R13!s3$9!sSE:3R12!s3$:!sSE;3R11!s3$;!sSE<3R1!s3%<!sSE=2R!wl%=!sRE>2R!x3%>!sRE?2R!x,%?!sRE@2R!x+%@!sREA2R!x'%A!sREB2R!x&%B!sREC2R!x%%C!sRED2R!x$%D!sREE2R!x#%E!sR=i2F3CLRpB212Fi2G3D16!s3$G!s9'H3D15!s3$H!s9'I3D14!s3$I!s9'J3D13!s3$J!s9'K3D12!s3$K!s9'L3D11!s3$L!s9'M3D10!s3$M!s9'N2D9!s2$N!s8'O2D8!s2$O!s8'P2D7!s2$P!s8'Q2D!u0%Q!s8'R2D!u/%!uU+S2D!u-%S!s8'T2D!u,%T!s8'U2D!u+%U!s8'V2D!u'%V!s8'W2D!u&%W!s8'X1D!s1$X!w7$Fi2Y2RT!s2$Yo").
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
