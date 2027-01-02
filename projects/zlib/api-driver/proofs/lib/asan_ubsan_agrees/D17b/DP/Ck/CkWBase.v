(* mmap-port CkWBase (CK_P): checksum_fuzzer's S0FuzzBase moved to the dsl's plain image by                  , then to set 17 by                    ; do not edit by hand. *)
(* reloc_lits: moved to the unpatched link (          ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require SymR2P.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Src_zlib_checksum_fuzzer_dsl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import LiaFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Abbreviation RSEGS := Src_zlib_checksum_fuzzer_dsl.M.loaded_segments.
Section FXG. Context {fx : FPState}.

(*                      (      G10, r2): the read-only window [RO_LO, RO_HI) = the Adler-32 reciprocal slot (the pc-relative
   load at adler32_z+0xb4) and the three CRC tables. On r2, as in 11-15, the slot sits 0x160 below crc_table and the window
   ends 0x1480 above it (crc_braid_table at +0x400, x2n_table at +0x1400), so the offsets 352 / 1376 / 5472 / 5600 below hold
   unchanged; RO_LO, RO_HI and AMAG are written as symbol plus offset (the 11-15 text had raw numerals). *)
Definition RO_LO : Z := (symaddr ((SymR2P.s_crc_table - 0x160)%Z)).
Definition RO_HI : Z := (symaddr ((SymR2P.s_crc_table + 0x1480)%Z)).
Definition RO_N : nat := Z.to_nat 5600.
Definition CTAB : Z := (symaddr ((SymR2P.s_crc_table + 0x0)%Z)).
Definition BTAB : Z := (symaddr ((SymR2P.s_crc_braid_table + 0x0)%Z)).
Definition X2NT : Z := (symaddr ((SymR2P.s_x2n_table + 0x0)%Z)).
Definition AMAG : Z := (symaddr ((SymR2P.s_crc_table - 0x160)%Z)).

(** the image's first loaded segment (read-only), by its record fields (11-15: the numerals of its bounds) *)
Definition RO_SEG_LO : Z := Z.of_N (seg_base Src_zlib_checksum_fuzzer_dsl_segment_000).
Definition RO_SEG_HI : Z := RO_SEG_LO + Z.of_N (seg_size Src_zlib_checksum_fuzzer_dsl_segment_000).

Definition img_ok (m : word -> option byte) : Prop :=
  forall i, (RO_LO <= i < RO_HI)%Z -> m (Z_to_bv 64 i) = None.

Lemma img_ok_of_hyp : forall m,
  (forall j, (0 <= j < 0x15e0)%Z -> m (Z_to_bv 64 (RO_LO + j)) = None) -> img_ok m.
Proof.
  intros m H i Hi. replace i with (RO_LO + (i - RO_LO))%Z by lia. apply H. unfold RO_LO, RO_HI in *. lia.
Qed.

Lemma wview_ro_none : forall m x, (RO_SEG_LO <= x < RO_SEG_HI)%Z ->
  m (Z_to_bv 64 x) = None -> wview RSEGS m (Z_to_bv 64 x) = None.
Proof.
  intros m x Hx Hm. unfold RO_SEG_HI, RO_SEG_LO in Hx.
  cbn [seg_base seg_size Src_zlib_checksum_fuzzer_dsl_segment_000 Z.of_N] in Hx.
  unfold wview. rewrite Hm. rewrite u64_lit by lia.
  cbn [find_segment M.loaded_segments Src_zlib_checksum_fuzzer_dsl_loaded_segments seg_base seg_size
       Src_zlib_checksum_fuzzer_dsl_segment_000 Z.of_N].
  rewrite (proj2 (Z.leb_le _ x)) by lia. rewrite (proj2 (Z.leb_le (x + 1) _)) by lia.
  reflexivity.
Qed.

Lemma store_ok_off_ro : forall m lo (N : nat),
  store_ok RSEGS m (Z_to_bv 64 lo) N = true -> (0 <= lo)%Z -> (lo + Z.of_nat N <= 2 ^ 64)%Z ->
  (0 < Z.of_nat N)%Z ->
  img_ok m -> (RO_HI <= lo \/ lo + Z.of_nat N <= RO_LO)%Z.
Proof.
  intros m lo N Hok Hlo Hhi HN Himg.
  destruct (Z.le_gt_cases RO_HI lo) as [|H1]; [left; assumption|].
  destruct (Z.le_gt_cases (lo + Z.of_nat N) RO_LO) as [|H2]; [right; assumption|].
  exfalso.
  assert (RB : (RO_SEG_LO <= RO_LO /\ RO_LO < RO_HI /\ RO_HI <= RO_SEG_HI /\ 0 < RO_LO)%Z)
    by (unfold RO_LO, RO_HI, RO_SEG_HI, RO_SEG_LO; cbn [seg_base seg_size Src_zlib_checksum_fuzzer_dsl_segment_000 Z.of_N]; lia).
  set (x := Z.max lo RO_LO).
  assert (Hx1 : (lo <= x < lo + Z.of_nat N)%Z) by (subst x; lia).
  assert (Hx2 : (RO_LO <= x < RO_HI)%Z) by (subst x; lia).
  apply (store_ok_all RSEGS m N (Z_to_bv 64 lo) ltac:(rewrite u64_lit by lia; lia) Hok (Z_to_bv 64 x)).
  - rewrite !u64_lit by lia. lia.
  - apply wview_ro_none; [lia|]. apply Himg. lia.
Qed.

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

Definition ro_bytes : list byte :=
  match rdn RSEGS (fun _ => None) (Z_to_bv 64 RO_LO) RO_N return list byte with Some bs => bs | None => @nil byte end.

Lemma rdn_ro_rom : rdn RSEGS (fun _ => None) (Z_to_bv 64 RO_LO) RO_N = Some ro_bytes.
Proof. vm_compute. reflexivity. Qed.

Lemma ro_len : length ro_bytes = RO_N.
Proof. vm_compute. reflexivity. Qed.

Lemma rdn_ro : forall m, img_ok m -> rdn RSEGS m (Z_to_bv 64 RO_LO) RO_N = Some ro_bytes.
Proof.
  intros m Hm. rewrite (rdn_img RSEGS m RO_LO RO_N RO_LO RO_HI Hm).
  - apply rdn_ro_rom.
  - unfold RO_LO; lia.
  - change (Z.of_nat RO_N) with 5600%Z. unfold RO_LO, RO_HI; lia.
  - unfold RO_LO; lia.
  - unfold RO_HI; lia.
Qed.

Lemma ro_read_sub : forall m (off : Z) (k : nat), img_ok m -> (0 <= off)%Z -> (off + Z.of_nat k <= 5600)%Z ->
  rdn RSEGS m (Z_to_bv 64 (RO_LO + off)) k = Some (sub ro_bytes (Z.to_nat off) k).
Proof.
  intros m off k Hm Hoff Hk.
  replace (Z_to_bv 64 (RO_LO + off)) with (at_ (Z_to_bv 64 RO_LO) (Z.of_nat (Z.to_nat off)))
    by (unfold at_, RO_LO; rewrite u64_lit by lia; f_equal; lia).
  apply (rdn_sub RSEGS m RO_N); [apply rdn_ro; exact Hm | unfold RO_N; lia].
Qed.

Definition ctab_bs (i : Z) : list byte := sub ro_bytes (Z.to_nat (352 + 4 * i)) 4.
Definition btab_bs (k i : Z) : list byte := sub ro_bytes (Z.to_nat (1376 + 1024 * k + 4 * i)) 4.
Definition x2n_bs (i : Z) : list byte := sub ro_bytes (Z.to_nat (5472 + 4 * i)) 4.
Definition amag_bs : list byte := sub ro_bytes (Z.to_nat 0) 8.

Lemma rd_ctab : forall m i, img_ok m -> 0 <= i < 256 ->
  rdn RSEGS m (Z_to_bv 64 (CTAB + 4 * i)) 4 = Some (ctab_bs i).
Proof.
  intros m i Hm Hi. unfold ctab_bs.
  replace (CTAB + 4 * i) with (RO_LO + (352 + 4 * i)) by (unfold CTAB, RO_LO; lia).
  apply ro_read_sub; [exact Hm | lia | change (Z.of_nat 4) with 4; lia].
Qed.

Lemma rd_btab : forall m k i, img_ok m -> 0 <= k < 4 -> 0 <= i < 256 ->
  rdn RSEGS m (Z_to_bv 64 (BTAB + 1024 * k + 4 * i)) 4 = Some (btab_bs k i).
Proof.
  intros m k i Hm Hk Hi. unfold btab_bs.
  replace (BTAB + 1024 * k + 4 * i) with (RO_LO + (1376 + 1024 * k + 4 * i)) by (unfold BTAB, RO_LO; lia).
  apply ro_read_sub; [exact Hm | lia | change (Z.of_nat 4) with 4; lia].
Qed.

Lemma rd_x2n : forall m i, img_ok m -> 0 <= i < 32 ->
  rdn RSEGS m (Z_to_bv 64 (X2NT + 4 * i)) 4 = Some (x2n_bs i).
Proof.
  intros m i Hm Hi. unfold x2n_bs.
  replace (X2NT + 4 * i) with (RO_LO + (5472 + 4 * i)) by (unfold X2NT, RO_LO; lia).
  apply ro_read_sub; [exact Hm | lia | change (Z.of_nat 4) with 4; lia].
Qed.

Lemma rd_amag : forall m, img_ok m ->
  rdn RSEGS m (Z_to_bv 64 AMAG) 8 = Some amag_bs.
Proof.
  intros m Hm. unfold amag_bs.
  replace AMAG with (RO_LO + 0) by reflexivity.
  rewrite (ro_read_sub m 0 8 Hm ltac:(lia) ltac:(change (Z.of_nat 8) with 8; lia)). reflexivity.
Qed.

Definition ctab_ok (i : Z) : bool := (bytes_le_to_Z (ctab_bs i) =? ctab i)%Z.
Definition btab_ok (k : Z) (i : Z) : bool := (bytes_le_to_Z (btab_bs k i) =? btab k i)%Z.
Definition x2n_ok (i : Z) : bool := (bytes_le_to_Z (x2n_bs i) =? x2n i)%Z.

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

Lemma x2n_bs_val : forall i, 0 <= i < 32 -> bytes_le_to_Z (x2n_bs i) = x2n i.
Proof.
  intros i Hi. apply Z.eqb_eq. apply (zallN_spec 32%N x2n_ok); [|exact Hi].
  vm_compute. reflexivity.
Qed.

Lemma amag_bs_val : bytes_le_to_Z amag_bs = AMAGIC.
Proof. vm_compute. reflexivity. Qed.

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

Lemma x2n_range : forall i, 0 <= i < 32 -> 0 <= x2n i < two32.
Proof.
  intros i Hi. pose proof (zallN_spec 32%N (u32_ok x2n) ltac:(vm_compute; reflexivity) i Hi) as H.
  unfold u32_ok in H. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

Definition nz32_ok (f : Z -> Z) (i : Z) : bool := negb (f i mod 4294967296 =? 0)%Z.

Lemma x2n_nz : forall i, 0 <= i < 32 -> x2n i mod two32 <> 0.
Proof.
  intros i Hi. pose proof (zallN_spec 32%N (nz32_ok x2n) ltac:(vm_compute; reflexivity) i Hi) as H.
  unfold nz32_ok in H. apply negb_true_iff in H. apply Z.eqb_neq in H. exact H.
Qed.

Lemma ctab_bs_v : forall i, 0 <= i < 256 -> bytes_le_to_Z (ctab_bs i) = bv_unsigned (Z_to_bv 64 (ctab i)).
Proof. intros i Hi. rewrite ctab_bs_val by lia. pose proof (ctab_range i Hi). rewrite u64_lit by lia. reflexivity. Qed.

Lemma btab_bs_v : forall k i, 0 <= k < 4 -> 0 <= i < 256 ->
  bytes_le_to_Z (btab_bs k i) = bv_unsigned (Z_to_bv 64 (btab k i)).
Proof. intros k i Hk Hi. rewrite btab_bs_val by lia. pose proof (btab_range k i Hk Hi). rewrite u64_lit by lia. reflexivity. Qed.

Lemma x2n_bs_v : forall i, 0 <= i < 32 -> bytes_le_to_Z (x2n_bs i) = bv_unsigned (Z_to_bv 64 (x2n i)).
Proof. intros i Hi. rewrite x2n_bs_val by lia. pose proof (x2n_range i Hi). rewrite u64_lit by lia. reflexivity. Qed.

Lemma amag_bs_v : bytes_le_to_Z amag_bs = bv_unsigned (Z_to_bv 64 AMAGIC).
Proof. rewrite amag_bs_val. reflexivity. Qed.

Definition FR : Z := 192.

Definition FRR (sp : word) : list (word * Z) := [(Z_to_bv 64 (bv_unsigned sp - FR), FR)].

Lemma stk_ok8 : forall (mem m : word -> option byte) (sp : word) (z : Z),
  store_ok RSEGS mem (Z_to_bv 64 (bv_unsigned sp - FR)) (Z.to_nat FR) = true ->
  (FR <= bv_unsigned sp)%Z -> mem_grows mem m ->
  (bv_unsigned sp - FR <= z)%Z -> (z + 8 <= bv_unsigned sp)%Z ->
  store_ok RSEGS m (Z_to_bv 64 z) 8 = true.
Proof.
  intros mem m sp z Hstk Hsp Hg Hlo Hhi. pose proof (u64_range sp). unfold FR in *.
  eapply store_ok_mono; [exact Hg|].
  eapply (store_ok_sub RSEGS mem (Z_to_bv 64 (bv_unsigned sp - 192)) _ 192 8);
    [u_norm; lia | exact Hstk | u_norm; lia
    | u_norm; change (Z.of_nat 8) with 8%Z; change (Z.of_nat 192) with 192%Z; lia].
Qed.

Lemma fm_w8 : forall (mem m : word -> option byte) (sp : word) (z : Z) (v : word),
  (FR <= bv_unsigned sp)%Z -> frame_mod mem m (FRR sp) ->
  (bv_unsigned sp - FR <= z)%Z -> (z + 8 <= bv_unsigned sp)%Z ->
  frame_mod mem (wbytes m (Z_to_bv 64 z) (word_to_le_bytes 8 v)) (FRR sp).
Proof.
  intros mem m sp z v Hsp Hf Hlo Hhi. pose proof (u64_range sp). unfold FR in *.
  eapply frame_mod_trans_same; [exact Hf|].
  eapply frame_mod_weaken;
    [| apply frame_mod_wbytes; rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; lia].
  intros a [Ha _]. split; [|exact I]. rewrite lenW8. change (Z.of_nat 8) with 8%Z.
  intros Hin. apply Ha. unfold FRR, FR, in_rng in *. revert Hin. u_norm. lia.
Qed.

Record fzH (mem : word -> option byte) (sp data : word) (n : Z) : Prop := FZH {
  Fn    : (1 <= n <= 1048576)%Z;
  Fdata : (1 <= bv_unsigned data)%Z;
  Fnw   : (bv_unsigned data + n < 2 ^ 64)%Z;
  Fsp   : (FR <= bv_unsigned sp)%Z;
  Frd   : forall i, (0 <= i < n)%Z -> exists b, rdn RSEGS mem (Z_to_bv 64 (bv_unsigned data + i)) 1 = Some [b];
  Fstk  : store_ok RSEGS mem (Z_to_bv 64 (bv_unsigned sp - FR)) (Z.to_nat FR) = true;
  Fimg  : img_ok mem }.

Section FZ.
  Variables (mem : word -> option byte) (sp data : word) (n : Z).
  Hypothesis H : fzH mem sp data n.

  Let usp := bv_unsigned sp.
  Let udata := bv_unsigned data.

  Definition MOK (m : word -> option byte) : Prop := frame_mod mem m (FRR sp) /\ img_ok m.

  Lemma MOK_mem : MOK mem.
  Proof. split; [apply frame_mod_refl | exact (Fimg _ _ _ _ H)]. Qed.

  Lemma MOK_img : forall m, MOK m -> img_ok m.
  Proof. intros m [_ Hi]. exact Hi. Qed.

  Lemma MOK_fm : forall m, MOK m -> frame_mod mem m (FRR sp).
  Proof. intros m [Hf _]. exact Hf. Qed.

  Lemma frame_off_ro : (RO_HI <= usp - FR)%Z \/ (usp <= RO_LO)%Z.
  Proof.
    destruct H. pose proof (u64_range sp).
    destruct (store_ok_off_ro mem (bv_unsigned sp - FR) (Z.to_nat FR) Fstk0 ltac:(unfold FR in *; lia)
                ltac:(unfold FR in *; lia) ltac:(unfold FR; lia) Fimg0); unfold FR in *; subst usp; lia.
  Qed.

  Lemma MOK_rd : forall m i, MOK m -> (0 <= i < n)%Z ->
    exists b, rdn RSEGS m (Z_to_bv 64 (udata + i)) 1 = Some [b].
  Proof.
    intros m i [[_ Hg] _] Hi. destruct (Frd _ _ _ _ H i Hi) as [b Hb].
    eapply rdn1_grows; [exact Hg | exact Hb].
  Qed.

  Lemma MOK_ok8 : forall m z, MOK m -> (usp - FR <= z)%Z -> (z + 8 <= usp)%Z ->
    store_ok RSEGS m (Z_to_bv 64 z) 8 = true.
  Proof.
    intros m z [[_ Hg] _] Hlo Hhi. destruct H.
    eapply stk_ok8; [exact Fstk0 | exact Fsp0 | exact Hg | exact Hlo | exact Hhi].
  Qed.

  Lemma MOK_w8 : forall m z (v : word), MOK m -> (usp - FR <= z)%Z -> (z + 8 <= usp)%Z ->
    MOK (wbytes m (Z_to_bv 64 z) (word_to_le_bytes 8 v)).
  Proof.
    intros m z v HM Hlo Hhi. pose proof HM as [Hf Hi]. pose proof frame_off_ro as Hro.
    destruct H. pose proof (u64_range sp). split.
    - apply fm_w8; assumption.
    - unfold FR in *.
      apply img_ok_wbytes; [exact Hi | |]; rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm;
        unfold RO_LO, RO_HI in *; subst usp; lia.
  Qed.
End FZ.
End FXG.
