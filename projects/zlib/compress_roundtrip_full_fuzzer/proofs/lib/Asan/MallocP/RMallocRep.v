(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 cc00d5677c6e5b3918d1e32b27f164f4 *)
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

(* L1a (            ,           ,           s2): the two-world form. The original plain image is named only as Src_zlib_gzio_fuzzer_repro.M and by position (ImgOS.ReproOSegs), so this file builds at mat-gz1 and at the patched materials alike *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.SysStep ubsan_halts.Lib.SFModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export ubsan_halts.Malloc.MallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export Asan.MallocP.F_syscalls.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.STree
  ubsan_halts.Spec.Malloc ubsan_halts.Spec.MallocCtrl ubsan_halts.Spec.Prog.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.CeilWin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.ZBridge.flia ::= first [ assumption
  | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.ZBridge.mlia ::=
  Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::= first [ exact I | lia
  | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Definition RCTX : Z := 0x3ee30.
Definition RMLOCK : Z := 0x3ee28.
Definition RLIBC : Z := 0x3edb8.
Definition RNEED_LOCKS : Z := 0x3edbb.
Definition RPAGE_SIZE : Z := 0x3ede8.
Definition RAUXV_CELL : Z := 0x3edc0.
Definition RSIZE_CLASSES : Z := (symaddr (Symbols.Plain.s_errmsgidx + 0x18)%Z).
Definition RDEBRUIJN : Z := (symaddr (Symbols.Plain.s_errmsgstr + 0x7a0)%Z).
Definition RSMALL_CNT : Z := 0x13ad0.
Definition RMED_CNT : Z := 0x13aeb.
Definition RGOT_SSP : Z := 0x2d738.
Definition RSSP_GUARD : Z := 0x3ed98.
Definition RATP : Z := 0x3eae8.
Definition RERRNO : Z := 0x3ea44.

Definition rget_meta_entry : Z := (symaddr (Symbols.Plain.s_printf_core + 0x7a8)%Z).
Definition rmalloc_entry : Z := (symaddr (Symbols.Plain.s_pad + 0x4)%Z).
Definition rfree_entry : Z := (symaddr (Symbols.Plain.s_printf_core + 0x5dc)%Z).
Definition ralloc_meta_entry : Z := (symaddr (Symbols.Plain.s_printf_core + 0xc90)%Z).
Definition ralloc_slot_entry : Z := (symaddr (Symbols.Plain.s_fmt_fp + 0x2a0)%Z).
Definition renframe_entry : Z := (symaddr (Symbols.Plain.s_fmt_fp + 0xb44)%Z).
Definition rnontrivial_free_entry : Z := (symaddr (Symbols.Plain.s_printf_core + 0x8b8)%Z).
Definition rmmap_entry : Z := (symaddr (Symbols.Plain.s_fmt_fp + 0xe10)%Z).
Definition rmunmap_entry : Z := (symaddr (Symbols.Plain.s_fmt_fp + 0xf44)%Z).
Definition rmprotect_entry : Z := (symaddr (Symbols.Plain.s_fmt_fp + 0xefc)%Z).
Definition rlock_entry : Z := 0x2c138.
Definition runlock_entry : Z := 0x2c3c0.

Definition ref_reserved : list (Z * Z) := [(0x10000, 0x6000); (0x16000, 0x17000); (0x2d000, 0x1000); (0x2e000, 0x12000)].








Definition rsec (d v : Z) : Z := if d =? 0 then v else v + bv_unsigned rr_secret.

Definition rctx_head_cells (st : mstate) : list cell :=
  let c := ctx st in
  [C8 (wz (rsec (c_init_done c) (c_secret c))); C4 (wz (c_init_done c)); C4 (wz (c_mmap_counter c));
   C8 (pw st (c_free_meta_head c)); C8 (pw st (c_avail_meta c));
   C8 (wz (c_avail_meta_count c)); C8 (wz (c_avail_meta_area_count c)); C8 (wz (c_meta_alloc_shift c));
   C8 (pw st (c_meta_area_head c)); C8 (pw st (c_meta_area_tail c)); C8 (pw st (c_avail_meta_areas c))].

Section MREP.
Variable st : mstate.
Variable m : word -> option byte.






Definition rregions_wf : Prop :=
  s_reserved st = ref_reserved
  /\ (forall rid r, (s_regions st) !! rid = Some r ->
        0 < r_base r /\ r_base r mod 4096 = 0 /\ 0 <= r_len r
        /\ r_base r + round_up_pg (r_len r) <= alloc_ceiling
        /\ ranges_free ref_reserved (r_base r) (round_up_pg (r_len r)) = true)
  /\ (forall rid1 r1 rid2 r2, (s_regions st) !! rid1 = Some r1 -> (s_regions st) !! rid2 = Some r2 -> rid1 <> rid2 ->
        r_base r1 + round_up_pg (r_len r1) <= lr_lo r2 \/ r_base r2 + round_up_pg (r_len r2) <= lr_lo r1)

  /\ (forall a ar, (s_areas st) !! a = Some ar ->
        exists r, (s_regions st) !! (fst a) = Some r /\ 0 <= snd a /\ snd a + 4096 <= round_up_pg (r_len r) /\ snd a mod 4096 = 0
                  /\ r_kind r <> RKGroup /\ lr_lo r <= r_base r + snd a)
  /\ (forall b gh, (s_groups st) !! b = Some gh ->
        exists r, (s_regions st) !! (fst b) = Some r /\ r_kind r = RKGroup /\ 0 <= snd b /\ snd b + 16 <= round_up_pg (r_len r) /\ snd b mod 16 = 0).


End MREP.

Definition rmrep_W (st : mstate) : list (Z * Z) :=
  (RCTX, RCTX + 928)
  :: map (fun kr : N * region => (r_base (snd kr), r_base (snd kr) + round_up_pg (r_len (snd kr)))) (map_to_list (s_regions st)).










Lemma rsec_init : forall d v, d <> 0 -> rsec d v = v + bv_unsigned rr_secret.
Proof. intros d v H. unfold rsec. destruct (Z.eqb_spec d 0); [lia|reflexivity]. Qed.

Lemma wz_mod64 : forall x, wz (x mod 2^64) = wz x.
Proof. intros x. apply bv_eq. unfold wz. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Z.mod_mod. lia. Qed.

Lemma rsec_range : forall x, 0 <= x mod 2^64 < 2^64.
Proof. intros x. apply Z.mod_pos_bound. lia. Qed.

Lemma rreserved_disjoint : forall b n, ranges_free ref_reserved b n = true ->
  (b + n <= 0x10000 \/ 0x16000 <= b) /\ ((b + n <= 0x16000 \/ 0x2d000 <= b)
  /\ (b + n <= 0x2d000 \/ 0x2e000 <= b) /\ (b + n <= 0x2e000 \/ 0x40000 <= b)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros b n H. unfold ranges_free, ref_reserved in H. cbn [forallb fst snd] in H.
  unfold iv_disjoint in H. rewrite !Bool.andb_true_iff, !Bool.orb_true_iff, !Z.leb_le in H. lia.
Qed.

Lemma rreserved_disjoint1 : forall b n, ranges_free ref_reserved b n = true -> 0 < n ->
  b + n <= 0x10000 \/ 0x40000 <= b.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros b n H Hn. pose proof (rreserved_disjoint b n H). lia. Qed.

Lemma rwr_in_image : forall st rid a len,
  rregions_wf st -> wr_in st rid a len ->
  ((a + len <= 0x2d000 \/ 0x2e000 <= a) /\ (a + len <= 0x2e000 \/ 0x40000 <= a)) /\ 0 <= a /\ a + len <= 2^64.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st rid a len (_ & WR & _) (r & Hr & H1 & H2 & H3).
  destruct (WR rid r Hr) as (B0 & _ & L0 & BC & RF). unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Malloc.MCEIL in BC; try (pose proof
    ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  destruct (rreserved_disjoint _ _ RF) as [_ D2]. pose proof (round_up_pg_ge (r_len r)). pose proof (lr_lo_ge r). lia.
Qed.

Lemma rwr_in_other : forall st rid a len rid' r',
  rregions_wf st -> wr_in st rid a len -> (s_regions st) !! rid' = Some r' -> rid' <> rid ->
  a + len <= lr_lo r' \/ r_base r' + round_up_pg (r_len r') <= a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st rid a len rid' r' (_ & _ & DJ & _) (r & Hr & H1 & H2 & H3) Hr' Hne.
  destruct (DJ rid r rid' r' Hr Hr' ltac:(congruence)); lia.
Qed.

Lemma rarea_lr_lo : forall st a ar r, rregions_wf st -> (s_areas st) !! a = Some ar -> (s_regions st) !! (fst a) = Some r ->
  lr_lo r <= r_base r + snd a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st a ar r (_ & _ & _ & WA & _) Ha Hr. destruct (WA a ar Ha) as (r0 & Hr0 & _ & _ & _ & _ & LO).
  rewrite Hr in Hr0. inversion Hr0; subst. exact LO.
Qed.










Lemma rarea_conc : forall st a ar, rregions_wf st -> (s_areas st) !! a = Some ar ->
  exists r, (s_regions st) !! (fst a) = Some r /\ conc st a = r_base r + snd a
            /\ 0 <= snd a /\ snd a + 4096 <= round_up_pg (r_len r) /\ snd a mod 4096 = 0 /\ r_kind r <> RKGroup
            /\ 0 < r_base r /\ r_base r mod 4096 = 0 /\ r_base r + round_up_pg (r_len r) <= alloc_ceiling.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st a ar (_ & WR & _ & WA & _) Ha. destruct (WA a ar Ha) as (r & Hr & A0 & A1 & AL & NK & _).
  destruct (WR _ r Hr) as (B0 & BAL & _ & BC & _).
  exists r. rewrite (conc_region' st a r Hr). repeat split; auto.
Qed.

Lemma rgroup_conc : forall st b gh, rregions_wf st -> (s_groups st) !! b = Some gh ->
  exists r, (s_regions st) !! (fst b) = Some r /\ conc st b = r_base r + snd b
            /\ r_kind r = RKGroup /\ 0 <= snd b /\ snd b + 16 <= round_up_pg (r_len r) /\ snd b mod 16 = 0
            /\ 0 < r_base r /\ r_base r + round_up_pg (r_len r) <= alloc_ceiling.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st b gh (_ & WR & _ & _ & WG) Hb. destruct (WG b gh Hb) as (r & Hr & K & B0 & B1 & AL).
  destruct (WR _ r Hr) as (R0 & _ & _ & RC & _).
  exists r. rewrite (conc_region' st b r Hr). repeat split; auto.
Qed.













End WithCeiling0.
