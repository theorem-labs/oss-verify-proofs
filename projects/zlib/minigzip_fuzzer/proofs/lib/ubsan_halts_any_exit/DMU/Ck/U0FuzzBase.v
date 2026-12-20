(* RELOCATED Tgt_minigzip_fuzzer_ubsan -> Tgt_minigzip_fuzzer_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]



 *)
(* RELOCATED Tgt_checksum_fuzzer_ubsan -> Tgt_minigzip_fuzzer_ubsan (cross-target law cku2du) by                                       from                                  + SPEC                                                       literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]
 *)
(* PORTED by                                  port-file --from zu0 --to nu0 from
   Addresses/idents were rewritten mechanically; see the port report. *)
(* [comment removed for export]














 *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU.
(* tablify: table AddrU.v md5 2ac0b5ffc44e56ced34430c32720630f, map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import
  PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac
  FuzzLib FuzzZ.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import LiaFast.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.cks Require Import CkTables.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [p04 fxgen] generic FP state instead of the pin [#[local] Existing Instance fx0.] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Abbreviation USEGS := Tgt_minigzip_fuzzer_ubsan.M.loaded_segments.
Section FXG. Context {fx : FPState}.

(* ========================================================================= *)
(** ** The .rodata window [0x10970, 0x12800) (minigzip-ubsan)                                  *)
(* ========================================================================= *)

Definition RO_LO : Z := AddrU.a_adler32_z_1.
Definition RO_HI : Z := AddrU.a_inflate_1.
Definition RO_N : nat := Z.to_nat 7824.
Definition CTAB : Z := AddrU.d_crc_table.
Definition BTAB : Z := AddrU.d_crc_braid_table.
(* pc-inflate U5 (b): x2n (the dsl's crc32_combine* only), not in minigzip-ubsan:
Definition X2NT : Z := AddrU.d_x2n_table.
*)
Definition AMAG : Z := AddrU.a_adler32_z_1.

Definition img_ok (m : word -> option byte) : Prop :=
  forall i, (RO_LO <= i < RO_HI)%Z -> m (Z_to_bv 64 i) = None.

Lemma img_ok_of_hyp : forall m,
  (forall j, (0 <= j < 0x1e90)%Z -> m (Z_to_bv 64 (AddrU.a_adler32_z_1 + j)) = None) -> img_ok m.
Proof.
  intros m H i Hi. unfold RO_LO, RO_HI in Hi.
  replace i with (AddrU.a_adler32_z_1 + (i - AddrU.a_adler32_z_1))%Z by lia. apply H. lia.
Qed.

(** An uncovered .rodata byte is not writable (segment 0 = [0x10000,0x16000) is r--). *)
Lemma wview_ro_none : forall m x, (AddrU.img_lo <= x < AddrU.seg1_lo)%Z ->
  m (Z_to_bv 64 x) = None -> wview USEGS m (Z_to_bv 64 x) = None.
Proof.
  intros m x Hx Hm. unfold wview. rewrite Hm. rewrite u64_lit by lia.
  cbn [find_segment M.loaded_segments Tgt_minigzip_fuzzer_ubsan_loaded_segments seg_base seg_size
       Tgt_minigzip_fuzzer_ubsan_segment_000 Z.of_N].
  replace ((65536 <=? x)%Z && (x + 1 <=? 65536 + 24576)%Z)%bool with true
    by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
  reflexivity.
Qed.

(** Hence a writable range misses the window. *)
Lemma store_ok_off_ro : forall m lo (N : nat),
  store_ok USEGS m (Z_to_bv 64 lo) N = true -> (0 <= lo)%Z -> (lo + Z.of_nat N <= 2 ^ 64)%Z ->
  (0 < Z.of_nat N)%Z ->
  img_ok m -> (RO_HI <= lo \/ lo + Z.of_nat N <= RO_LO)%Z.
Proof.
  intros m lo N Hok Hlo Hhi HN Himg.
  destruct (Z.le_gt_cases RO_HI lo) as [|H1]; [left; assumption|].
  destruct (Z.le_gt_cases (lo + Z.of_nat N) RO_LO) as [|H2]; [right; assumption|].
  exfalso. unfold RO_LO, RO_HI in *.
  set (x := Z.max lo AddrU.a_adler32_z_1).
  assert (Hx1 : (lo <= x < lo + Z.of_nat N)%Z) by (subst x; lia).
  assert (Hx2 : (AddrU.a_adler32_z_1 <= x < AddrU.a_inflate_1)%Z) by (subst x; lia).
  apply (store_ok_all USEGS m N (Z_to_bv 64 lo) ltac:(rewrite u64_lit by lia; lia) Hok (Z_to_bv 64 x)).
  - rewrite !u64_lit by lia. lia.
  - apply wview_ro_none; [lia|]. apply Himg. unfold RO_LO, RO_HI. lia.
Qed.

(** Writes outside the window keep it uncovered. *)
Lemma img_ok_wbytes : forall m (wa : word) bs,
  img_ok m ->
  (bv_unsigned wa + Z.of_nat (length bs) <= RO_LO \/ RO_HI <= bv_unsigned wa)%Z ->
  (bv_unsigned wa + Z.of_nat (length bs) <= 2 ^ 64)%Z ->
  img_ok (wbytes m wa bs).
Proof.
  intros m wa bs Hi Hout Hnw i Hr. unfold RO_LO, RO_HI in *.
  rewrite wbytes_outside; [apply Hi; exact Hr | | exact Hnw].
  unfold in_rng. rewrite u64_lit by lia. lia.
Qed.

(* ---- the whole window as image bytes ---- *)

Definition ro_bytes : list byte :=
  match rdn USEGS (fun _ => None) (Z_to_bv 64 RO_LO) RO_N return list byte with Some bs => bs | None => @nil byte end.

Lemma rdn_ro_rom : rdn USEGS (fun _ => None) (Z_to_bv 64 RO_LO) RO_N = Some ro_bytes.
Proof. vm_compute. reflexivity. Qed.

Lemma rdn_ro : forall m, img_ok m -> rdn USEGS m (Z_to_bv 64 RO_LO) RO_N = Some ro_bytes.
Proof.
  intros m Hm. rewrite (rdn_img USEGS m RO_LO RO_N RO_LO RO_HI Hm).
  - apply rdn_ro_rom.
  - unfold RO_LO; lia.
  - change (Z.of_nat RO_N) with 7824%Z. unfold RO_LO, RO_HI; lia.
  - unfold RO_LO; lia.
  - unfold RO_HI; lia.
Qed.

(** any sub-range of the window *)
Lemma ro_read_sub : forall m (off : Z) (k : nat), img_ok m -> (0 <= off)%Z -> (off + Z.of_nat k <= 7824)%Z ->
  rdn USEGS m (Z_to_bv 64 (RO_LO + off)) k = Some (sub ro_bytes (Z.to_nat off) k).
Proof.
  intros m off k Hm Hoff Hk.
  replace (Z_to_bv 64 (RO_LO + off)) with (at_ (Z_to_bv 64 RO_LO) (Z.of_nat (Z.to_nat off)))
    by (unfold at_, RO_LO; rewrite u64_lit by lia; f_equal; lia).
  apply (rdn_sub USEGS m RO_N); [apply rdn_ro; exact Hm | unfold RO_N; lia].
Qed.

(* ========================================================================= *)
(** ** The four tables, as image bytes, and their values                      *)
(* ========================================================================= *)

Definition ctab_bs (i : Z) : list byte := sub ro_bytes (Z.to_nat (96 + 4 * i)) 4.
Definition btab_bs (k i : Z) : list byte := sub ro_bytes (Z.to_nat (1120 + 1024 * k + 4 * i)) 4.
(* pc-inflate U5 (b): x2n (the dsl's crc32_combine* only), not in minigzip-ubsan:
Definition x2n_bs (i : Z) : list byte := sub ro_bytes (Z.to_nat (5428 + 4 * i)) 4.
*)
Definition amag_bs : list byte := sub ro_bytes (Z.to_nat 0) 8.

Lemma rd_ctab : forall m i, img_ok m -> 0 <= i < 256 ->
  rdn USEGS m (Z_to_bv 64 (CTAB + 4 * i)) 4 = Some (ctab_bs i).
Proof.
  intros m i Hm Hi. unfold ctab_bs.
  replace (CTAB + 4 * i) with (RO_LO + (96 + 4 * i)) by (unfold CTAB, RO_LO; lia).
  apply ro_read_sub; [exact Hm | lia | change (Z.of_nat 4) with 4; lia].
Qed.

Lemma rd_btab : forall m k i, img_ok m -> 0 <= k < 4 -> 0 <= i < 256 ->
  rdn USEGS m (Z_to_bv 64 (BTAB + 1024 * k + 4 * i)) 4 = Some (btab_bs k i).
Proof.
  intros m k i Hm Hk Hi. unfold btab_bs.
  replace (BTAB + 1024 * k + 4 * i) with (RO_LO + (1120 + 1024 * k + 4 * i)) by (unfold BTAB, RO_LO; lia).
  apply ro_read_sub; [exact Hm | lia | change (Z.of_nat 4) with 4; lia].
Qed.

(* pc-inflate U5 (b): x2n (the dsl's crc32_combine* only), not in minigzip-ubsan:
Lemma rd_x2n : forall m i, img_ok m -> 0 <= i < 32 ->
  rdn USEGS m (Z_to_bv 64 (X2NT + 4 * i)) 4 = Some (x2n_bs i).
Proof.
  intros m i Hm Hi. unfold x2n_bs.
  replace (X2NT + 4 * i) with (RO_LO + (5428 + 4 * i)) by (unfold X2NT, RO_LO; lia).
  apply ro_read_sub; [exact Hm | lia | change (Z.of_nat 4) with 4; lia].
Qed.
*)

Lemma rd_amag : forall m, img_ok m ->
  rdn USEGS m (Z_to_bv 64 AMAG) 8 = Some amag_bs.
Proof.
  intros m Hm. unfold amag_bs.
  replace AMAG with (RO_LO + 0) by reflexivity.
  rewrite (ro_read_sub m 0 8 Hm ltac:(lia) ltac:(change (Z.of_nat 8) with 8; lia)). reflexivity.
Qed.
(** the values: identified with cmath's literal tables by computation *)
Definition ctab_ok (i : Z) : bool := (bytes_le_to_Z (ctab_bs i) =? ctab i)%Z.
Definition btab_ok (k : Z) (i : Z) : bool := (bytes_le_to_Z (btab_bs k i) =? btab k i)%Z.
(* pc-inflate U5 (b): x2n (the dsl's crc32_combine* only), not in minigzip-ubsan:
Definition x2n_ok (i : Z) : bool := (bytes_le_to_Z (x2n_bs i) =? x2n i)%Z.
*)

Lemma ctab_bs_val : forall i, 0 <= i < 256 -> bytes_le_to_Z (ctab_bs i) = ctab i.
Proof.
  intros i Hi. apply Z.eqb_eq. apply (zallN_spec 256%N ctab_ok); [|exact Hi].
  vm_compute. reflexivity.
Qed.

Lemma btab_bs_val : forall k i, 0 <= k < 4 -> 0 <= i < 256 -> bytes_le_to_Z (btab_bs k i) = btab k i.
Proof.
  intros k i Hk Hi.
  assert (E : k = 0 \/ k = 1 \/ k = 2 \/ k = 3) by lia.
  destruct E as [-> | [-> | [-> | ->]]]; apply Z.eqb_eq.
  - apply (zallN_spec 256%N (btab_ok 0)); [vm_compute; reflexivity | exact Hi].
  - apply (zallN_spec 256%N (btab_ok 1)); [vm_compute; reflexivity | exact Hi].
  - apply (zallN_spec 256%N (btab_ok 2)); [vm_compute; reflexivity | exact Hi].
  - apply (zallN_spec 256%N (btab_ok 3)); [vm_compute; reflexivity | exact Hi].
Qed.

(* pc-inflate U5 (b): x2n (the dsl's crc32_combine* only), not in minigzip-ubsan:
Lemma x2n_bs_val : forall i, 0 <= i < 32 -> bytes_le_to_Z (x2n_bs i) = x2n i.
Proof.
  intros i Hi. apply Z.eqb_eq. apply (zallN_spec 32%N x2n_ok); [|exact Hi].
  vm_compute. reflexivity.
Qed.
*)

Lemma amag_bs_val : bytes_le_to_Z amag_bs = AMAGIC.
Proof. vm_compute. reflexivity. Qed.

(** ranges of the table values (u32) *)
Definition u32_ok (f : Z -> Z) (i : Z) : bool := ((0 <=? f i) && (f i <? 4294967296))%Z%bool.

Lemma ctab_range : forall i, 0 <= i < 256 -> 0 <= ctab i < two32.
Proof.
  intros i Hi. pose proof (zallN_spec 256%N (u32_ok ctab) ltac:(vm_compute; reflexivity) i Hi) as H.
  unfold u32_ok in H. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

Lemma btab_range : forall k i, 0 <= k < 4 -> 0 <= i < 256 -> 0 <= btab k i < two32.
Proof.
  intros k i Hk Hi.
  assert (E : k = 0 \/ k = 1 \/ k = 2 \/ k = 3) by lia.
  assert (G : forall kk, zall (N.to_nat 256) (u32_ok (btab kk)) 0 = true -> 0 <= btab kk i < two32).
  { intros kk Hz. pose proof (zallN_spec 256%N (u32_ok (btab kk)) Hz i Hi) as H.
    unfold u32_ok in H. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia. }
  destruct E as [-> | [-> | [-> | ->]]]; apply G; vm_compute; reflexivity.
Qed.

(* pc-inflate U5 (b): x2n (the dsl's crc32_combine* only), not in minigzip-ubsan:
Lemma x2n_range : forall i, 0 <= i < 32 -> 0 <= x2n i < two32.
Proof.
  intros i Hi. pose proof (zallN_spec 32%N (u32_ok x2n) ltac:(vm_compute; reflexivity) i Hi) as H.
  unfold u32_ok in H. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.
*)

Definition nz32_ok (f : Z -> Z) (i : Z) : bool := negb (f i mod 4294967296 =? 0)%Z.

(* pc-inflate U5 (b): x2n (the dsl's crc32_combine* only), not in minigzip-ubsan:
Lemma x2n_nz : forall i, 0 <= i < 32 -> x2n i mod two32 <> 0.
Proof.
  intros i Hi. pose proof (zallN_spec 32%N (nz32_ok x2n) ltac:(vm_compute; reflexivity) i Hi) as H.
  unfold nz32_ok in H. apply negb_true_iff in H. apply Z.eqb_neq in H. exact H.
Qed.
*)

(** the [v] argument of [step_lw]/[step_lwu]: value spelled [Z_to_bv 64 t] *)
Lemma ctab_bs_v : forall i, 0 <= i < 256 -> bytes_le_to_Z (ctab_bs i) = bv_unsigned (Z_to_bv 64 (ctab i)).
Proof. intros i Hi. rewrite ctab_bs_val by lia. pose proof (ctab_range i Hi). rewrite u64_lit by lia. reflexivity. Qed.

Lemma btab_bs_v : forall k i, 0 <= k < 4 -> 0 <= i < 256 ->
  bytes_le_to_Z (btab_bs k i) = bv_unsigned (Z_to_bv 64 (btab k i)).
Proof. intros k i Hk Hi. rewrite btab_bs_val by lia. pose proof (btab_range k i Hk Hi). rewrite u64_lit by lia. reflexivity. Qed.

(* pc-inflate U5 (b): x2n (the dsl's crc32_combine* only), not in minigzip-ubsan:
Lemma x2n_bs_v : forall i, 0 <= i < 32 -> bytes_le_to_Z (x2n_bs i) = bv_unsigned (Z_to_bv 64 (x2n i)).
Proof. intros i Hi. rewrite x2n_bs_val by lia. pose proof (x2n_range i Hi). rewrite u64_lit by lia. reflexivity. Qed.
*)

Lemma amag_bs_v : bytes_le_to_Z amag_bs = bv_unsigned (Z_to_bv 64 AMAGIC).
Proof. rewrite amag_bs_val. reflexivity. Qed.
End FXG.
