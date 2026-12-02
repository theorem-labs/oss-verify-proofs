(* reloc14 6f456293fc41a1a9b4a9ca5db271b649 *)
(*                    (         piece (B), part 2, the room;           item 1; DEV r0, on MokInvA r11): the instance's
   held cap H_A, the maxima, MokInvA r11's CAPH at them, and ROOM_MAX's three inequalities at the run's limit.
   - H_A c := ALLOC_CAP_A / size_of_class c, with ALLOC_CAP_A J3's satisfiable per-class carving cap (J3CapSites.caps_ok_A:
     UWIN - 2 K_USER_MAP - 64). OwnA's alloc_capA gives `held st [] 0 c <= H_A c` by acap's exact count (piece B's HPRE).
   - CARVE_MAX_A: the 31 classes' carve bound at H_A (HwFaA.cls_carve_max: user bytes under hw_ok, the free array under
     fa_ok) plus the extra page; CAPH by HwFaA.cls_carved_le, class by class.
   - PTR_MAX_A = K_PTRARR_RESERVE (OwnA's a_nres bound fills it: caps_okA's last inequality); SEC_MAX_A = MokReqA's
     SEC_LIVE plus the quarantine's large maps (its bytes Q_MAX + Q_CACHE, at most QSEC chunks, each map within 12296
     of its chunk), rounded up; RMAP_MAX_A = read_all's largest buffer's map; NMAX_A pages; LIM_A = lps's
     target_alloc_limit (512 GiB).
   - ROOM_MAX at the start-up's constants under explicit bounds (NL0 <= 2^30, NA0 <= 5 * 2^20 pages (the start's
     A0_PAGES is 4,795,190,                 ), N0 <= 2^12 entries,
     Y0 <= 2^45 bytes, K_SEC <= 2^22): the start-up facts must meet these. NEW. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import AsanCtrl AsanCtrlProps AsanQTot.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Gap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import OwnA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokInvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.MokA Require HwFaA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokReqA.
Import ListNotations.
Open Scope Z_scope.

Definition ALLOC_CAP_A : Z := UWIN - 2 * K_USER_MAP - 64.
Definition H_A (c : Z) : Z := ALLOC_CAP_A / size_of_class c.
Definition CARVE_MAX_A : Z := fold_right Z.add 0 (map (HwFaA.cls_carve_max H_A) (map Z.of_nat (seq 1 31))) + 0x1000.
Definition PTR_MAX_A : Z := K_PTRARR_RESERVE.
Definition SEC_MAX_A : Z := MokReqA.SEC_LIVE + 536870912.
Definition RMAP_MAX_A : Z := MokReqA.RQ_MAX + 12296.
Definition NMAX_A : nat := Z.to_nat 16777216.
Definition LIM_A : Z := 0x8000000000.

Lemma CARVE_MAX_A_val : CARVE_MAX_A = 33826206752.
Proof. vm_compute. reflexivity. Qed.

Lemma sum_le : forall (f g : Z -> Z) l, (forall c, In c l -> f c <= g c) ->
  fold_right Z.add 0 (map f l) <= fold_right Z.add 0 (map g l).
Proof.
  intros f g l; induction l as [|c l IH]; intros H; cbn [map fold_right]; [lia|].
  pose proof (H c (or_introl eq_refl)). pose proof (IH (fun c' Hc' => H c' (or_intror Hc'))). lia.
Qed.

(** CAPH (MokInvA r11) at H_A: the carving is at most CARVE_MAX_A *)
Theorem caph_A : MokInvA.CAPH H_A CARVE_MAX_A.
Proof.
  intros st HK HA HW HF. unfold MokInvA.carved_total, CARVE_MAX_A.
  apply Z.add_le_mono_r. apply sum_le. intros c Hc.
  apply in_map_iff in Hc as (k & <- & Hk). apply in_seq in Hk.
  apply HwFaA.cls_carved_le; [exact HK| exact HW| exact HF| lia].
Qed.

(**             's CAPC (       item 3), the per-class form: each class within cls_carve_max H_A gives the carving
    within CARVE_MAX_A (fa_ok fails in the middle of populate, so the walk reads the class bounds, not CAPH's premises) *)
Theorem capc_A : forall st, (forall c, 1 <= c <= 31 ->
    c_mapped_user (get_cls st c) + c_mapped_free_array (get_cls st c) <= HwFaA.cls_carve_max H_A c) ->
  MokInvA.carved_total st <= CARVE_MAX_A.
Proof.
  intros st HB. unfold MokInvA.carved_total, CARVE_MAX_A.
  apply Z.add_le_mono_r. apply sum_le. intros c Hc.
  apply in_map_iff in Hc as (k & <- & Hk). apply in_seq in Hk. apply HB. lia.
Qed.

(** ROOM_MAX (MokInvA r11) at the maxima, for start-up constants within the bounds *)
Theorem room_max_A : forall NL0 NA0 N0 Y0 K_SEC,
  0 <= NL0 <= 2 ^ 30 -> 0 <= NA0 <= 5 * 2 ^ 20 -> 0 <= N0 <= 2 ^ 12 -> 0 <= Y0 <= 2 ^ 45 -> 0 <= K_SEC <= 2 ^ 22 ->
  MokInvA.ROOM_MAX NMAX_A NL0 NA0 N0 Y0 CARVE_MAX_A PTR_MAX_A SEC_MAX_A K_SEC RMAP_MAX_A LIM_A.
Proof.
  intros NL0 NA0 N0 Y0 K_SEC H1 H2 H3 H4 H5. unfold MokInvA.ROOM_MAX.
  rewrite CARVE_MAX_A_val. unfold NMAX_A. rewrite Z2Nat.id by lia.
  unfold PTR_MAX_A, SEC_MAX_A, RMAP_MAX_A, LIM_A, MokReqA.SEC_LIVE, MokReqA.RQ_MAX, K_PTRARR_RESERVE,
    K_CHUNKS_BLOCK, page_size, Gap.CEIL, Gap.FLOOR.
  split.
  { lia. }
  split.
  { change ((33826206752 + 8388608 + (2147483648 + 536870912)) / 8 / 4096) with 1114469.   (*                     at CARVE_MAX_A = 33826206752 *)
    change ((2147483648 + 536870912) / (2 * 4096)) with 327680. change (8388608 / (8 * 16384)) with 64. lia. }
  change ((2147483648 + 536870912) / (2 * 4096)) with 327680. lia.
Qed.
