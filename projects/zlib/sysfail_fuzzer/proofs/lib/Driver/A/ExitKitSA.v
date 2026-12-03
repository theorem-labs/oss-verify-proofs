(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg RTlsA StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Notation EX_TID := (addr! (AddrAS.d_builtin_tls + 0x20)) (only parsing).
Notation EX_LOCK := AddrAS.d_exit__exit_lock (only parsing).
Notation EX_NEEDLOCKS := (addr! (AddrAS.d___libc + 0x3)) (only parsing).
Notation EX_ATX := AddrAS.d_finished_atexit (only parsing).
Notation EX_COV := AddrAS.d__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE%Z (only parsing).
Notation EX_FIN := AddrAS.d___do_fini____finalized (only parsing).
Notation EX_GREG := AddrAS.d____asan_globals_registered (only parsing).
Notation EX_DSO := AddrAS.d___dso_handle (only parsing).
Notation EX_OFL := AddrAS.d_ofl_head (only parsing).
Notation EX_STDIN_USED := AddrAS.d___stdin_used (only parsing).
Notation EX_STDOUT_USED := AddrAS.d___stdout_used (only parsing).
Notation EX_STDERR_USED := AddrAS.d___stderr_used (only parsing).
Notation RSTDIN_A := AddrAS.d___stdin_FILE (only parsing).
Notation EX_RET := (addr! (AddrAS.f_exit + 0x6c)) (only parsing).
Notation EX_GLOBALS := AddrAS.sec_asan_globals_lo (only parsing).
Notation EX_NGLOBALS := 291%Z (only parsing).

Definition EX_DTORS_SA : list Z :=
  [AddrAS.f_dsl__asan__module_dtor; AddrAS.f_compress__asan__module_dtor; AddrAS.f_crc32__asan__module_dtor;
   AddrAS.f_deflate__asan__module_dtor; AddrAS.f_gzlib__asan__module_dtor; AddrAS.f_gzread__asan__module_dtor;
   AddrAS.f_gzwrite__asan__module_dtor; AddrAS.f_inflate__asan__module_dtor; AddrAS.f_infback__asan__module_dtor;
   AddrAS.f_inftrees__asan__module_dtor; AddrAS.f_inffast__asan__module_dtor; AddrAS.f_trees__asan__module_dtor;
   AddrAS.f_uncompr__asan__module_dtor; AddrAS.f_zutil__asan__module_dtor].

Definition stdin_cellsSA : list cell :=
  [C4 (Z_to_bv 64 9); C4 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 AddrAS.f___stdio_close); C8 z64; C8 z64; C8 z64; C8 z64;
   C8 (Z_to_bv 64 AddrAS.f___stdio_read); C8 z64; C8 (Z_to_bv 64 AddrAS.f___stdio_seek);
   C8 (Z_to_bv 64 (addr! (AddrAS.d_stdin__buf + 8))); C8 (Z_to_bv 64 1024); C8 z64; C8 z64;
   C4 z64; C4 z64; C8 z64; C4 z64; C4 (Z_to_bv 64 0xffffffff)].

Definition atx_cellsSA (m : mem) : Prop :=
  rw_cells psegsAS m AddrAS.d_finished_atexit [C1 (Z_to_bv 8 0)]
  /\ rw_cells psegsAS m (addr! (AddrAS.d_finished_atexit + 4)) [C4 z64]
  /\ rw_cells psegsAS m (addr! (AddrAS.d_finished_atexit + 8)) [C4 (Z_to_bv 64 1)]
  /\ rw_cells psegsAS m (addr! (AddrAS.d_finished_atexit + 16))
       [C8 (Z_to_bv 64 (addr! (AddrAS.d_finished_atexit + 24))); C8 z64; C8 (Z_to_bv 64 AddrAS.f_call)]
  /\ rw_cells psegsAS m (addr! (AddrAS.d_finished_atexit + 288)) [C8 (Z_to_bv 64 AddrAS.f___sanitizer_cov_dump)].

Definition exit_cellsSA (m : mem) : Prop :=
  (exists t, 0 < t < 2 ^ 31 /\ rw_cells psegsAS m EX_TID [C4 (Z_to_bv 64 t)])
  /\ rw_cells psegsAS m EX_LOCK [C4 z64] /\ rw_cells psegsAS m EX_NEEDLOCKS [C1 (Z_to_bv 8 0)]
  /\ atx_cellsSA m /\ rw_cells psegsAS m EX_COV [C1 (Z_to_bv 8 0)]
  /\ rw_cells psegsAS m EX_FIN [C1 (Z_to_bv 8 0)] /\ (exists dso, rw_cells psegsAS m EX_DSO [C8 dso])
  /\ rw_cells psegsAS m EX_GREG [C8 (Z_to_bv 64 1)]
  /\ rw_cells psegsAS m EX_OFL [C8 z64]
  /\ rw_cells psegsAS m EX_STDIN_USED [C8 (Z_to_bv 64 RSTDIN_A)] /\ rw_cells psegsAS m RSTDIN_A stdin_cellsSA
  /\ rw_cells psegsAS m EX_STDOUT_USED [C8 (Z_to_bv 64 RSTDOUT)] /\ rw_cells psegsAS m EX_STDERR_USED [C8 (Z_to_bv 64 RSTDERR)]
  /\ stderr_file m
  /\ (exists guard, rw_cells psegsAS m ssp_guard [C8 guard]).

Definition exit_cell_addrSA (a : Z) : Prop :=
  (EX_TID <= a < EX_TID + 4) \/ (EX_LOCK <= a < EX_LOCK + 4) \/ (EX_NEEDLOCKS <= a < EX_NEEDLOCKS + 1)
  \/ (EX_ATX <= a < EX_ATX + 40) \/ (EX_ATX + 288 <= a < EX_ATX + 296) \/ (EX_COV <= a < EX_COV + 1)
  \/ (EX_FIN <= a < EX_FIN + 1) \/ (EX_DSO <= a < EX_DSO + 8) \/ (EX_GREG <= a < EX_GREG + 8)
  \/ (EX_OFL <= a < EX_OFL + 8) \/ (EX_STDIN_USED <= a < EX_STDIN_USED + 8) \/ (RSTDIN_A <= a < RSTDIN_A + 144)
  \/ (EX_STDOUT_USED <= a < EX_STDOUT_USED + 8) \/ (EX_STDERR_USED <= a < EX_STDERR_USED + 8)
  \/ (RSTDERR <= a < RSTDERR + 232) \/ (ssp_guard <= a < ssp_guard + 8).

Lemma exit_cellsSA_frame : forall (m m' : mem), exit_cellsSA m -> DrvAgree.magree psegsAS exit_cell_addrSA m m' ->
  exit_cellsSA m'.
Proof.
Local Ltac tr AG H :=
    eapply (DrvAgree.rw_cells_magree psegsAS _ _ _ _ _ AG H); intros a Ha;
    cbn [cells_size csize Nat.add file_cells stdin_cellsSA] in Ha;
    unfold exit_cell_addrSA, ssp_guard in *; lia.
  intros m m' (T & L & NL & ATX & COV & FIN & DSO & GREG & OFL & SIU & SIN & SOU & SEU & SEF & GU) AG.
  destruct T as (t & Ht & HT). destruct DSO as (dso & HD). destruct GU as (g & HG).
  destruct ATX as (A1 & A2 & A3 & A4 & A5). destruct SEF as (fl & md & e & we & tl & SE).
  unfold exit_cellsSA, atx_cellsSA, stderr_file.
  split; [exists t; split; [exact Ht| tr AG HT]|].
  split; [tr AG L|]. split; [tr AG NL|].
  split; [split; [tr AG A1|]; split; [tr AG A2|]; split; [tr AG A3|]; split; [tr AG A4| tr AG A5]|].
  split; [tr AG COV|]. split; [tr AG FIN|]. split; [exists dso; tr AG HD|]. split; [tr AG GREG|].
  split; [tr AG OFL|]. split; [tr AG SIU|]. split; [tr AG SIN|]. split; [tr AG SOU|]. split; [tr AG SEU|].
  split; [exists fl, md, e, we, tl; tr AG SE| exists g; tr AG HG].
Qed.

Lemma magree_weakenSA : forall (P Q : Z -> Prop) (m m' : mem),
  DrvAgree.magree psegsAS P m m' -> (forall a, Q a -> P a) -> DrvAgree.magree psegsAS Q m m'.
Proof.
  intros P Q m m' H HQP a Ha HQ. exact (H a Ha (HQP a HQ)).
Qed.

Definition locale_tlsSA (a : Z) : Prop := RATP_A - 48 <= a < RATP_A - 40.

Lemma Z_to_le_bytes_bytes_le_to_ZSA : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|].
  cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb. cbn in Hb.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N].
    rewrite <- Z.land_ones by lia. rewrite Z.land_lor_distr_l.
    rewrite (Z.land_ones (bv_unsigned b) 8) by lia. rewrite Z.mod_small by lia.
    replace (Z.land (Z.shiftl (bytes_le_to_Z bs) 8) (Z.ones 8)) with 0; [rewrite Z.lor_0_r; reflexivity|].
    symmetry. apply Z.bits_inj'. intros k Hk. rewrite Z.land_spec, Z.bits_0. destruct (Z.ltb_spec0 k 8).
    + rewrite Z.shiftl_spec_low by lia. reflexivity.
    + rewrite (Z.ones_spec_high 8) by lia. apply Bool.andb_false_r.
  - rewrite Z.shiftr_lor. rewrite (Z.shiftr_div_pow2 (bv_unsigned b) 8) by lia. rewrite Z.div_small by lia.
    rewrite Z.lor_0_l. rewrite Z.shiftr_shiftl_l by lia. rewrite Z.sub_diag, Z.shiftl_0_r. exact IH.
Qed.

Lemma le8_surjSA : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs L. unfold le8, word_to_le_bytes, le_bytes_to_word. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  cbn [Z.of_N]. rewrite (Z_to_le_bytes_mod 8 _ 64) by lia. rewrite <- L at 1. apply Z_to_le_bytes_bytes_le_to_ZSA.
Qed.

Lemma rom8_ro_cellsSA : forall (m : word -> option byte) (A : Z), 0 <= A -> A + 8 <= 2^64 ->
  (forall i, 0 <= i < 8 -> seg_rom psegsAS (Mem.wa (A + i)) <> None) -> exists c, ro_cells psegsAS m A [C8 c].
Proof.
  intros m A HA HB HR.
  set (bs := map (fun i : nat => match mrd psegsAS m (wa (A + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end) (seq 0 8)).
  assert (LB : length bs = 8%nat) by (unfold bs; rewrite length_map, length_seq; reflexivity).
  exists (le_bytes_to_word bs). unfold ro_cells, cells_at. split; [cbn; tauto|].
  cbn [cells_bytes cbytes]. rewrite app_nil_r. rewrite (le8_surjSA bs LB).
  split; [lia|]. split; [rewrite LB; lia|].
  intros i Hi. rewrite LB in Hi. unfold bs. rewrite nth_error_map, nth_error_seq.
  replace (i <? 8)%nat with true by (symmetry; apply Nat.ltb_lt; lia). cbn [option_map]. replace (0 + i)%nat with i by lia.
  destruct (mrd psegsAS m (wa (A + Z.of_nat i))) eqn:E; [reflexivity|].
  exfalso. unfold mrd in E. destruct (m (wa (A + Z.of_nat i))); [discriminate|].
  apply (HR (Z.of_nat i)); [lia| exact E].
Qed.

Lemma LOCALE_OK_magreeSA : forall (P : Z -> Prop) m m', magree psegsAS P m m' -> (forall a, locale_tlsSA a -> P a) ->
  GzLocaleP.LOCALE_OK psegsAS m (Z_to_bv 64 RATP_A) -> GzLocaleP.LOCALE_OK psegsAS m' (Z_to_bv 64 RATP_A).
Proof.
  intros P m m' AG HP (T & L & c & C1 & C2 & R). split; [exact T|].
  pose proof (cells_at_bound psegsAS m _ _ C2) as (B1 & B2). cbn [cells_size csize] in B2.
  destruct (rom8_ro_cellsSA m' (bv_unsigned L + 40)) as [c' C2']; [lia| lia| exact R|].
  exists L, c'. split; [| split; [exact C2'| exact R]].
  assert (ER : bv_unsigned (Z_to_bv 64 RATP_A) = RATP_A) by (unfold RATP_A; vm_compute; reflexivity).
  unfold ro_cells, cells_at in C1 |- *. destruct C1 as [W1 B1']. split; [exact W1|].
  eapply bytes_at_magree; [exact AG| exact B1'|].
  intros a Ha. apply HP. unfold locale_tlsSA. rewrite ER in Ha. cbn [cells_bytes cbytes] in Ha.
  rewrite app_nil_r, length_le8 in Ha. lia.
Qed.

Section ExitKitSA.
  Variable UPRE : mem -> Prop.
  Variable UADDR : Z -> Prop.
  Hypothesis UPRE_frame : forall m m', UPRE m -> DrvAgree.magree psegsAS UADDR m m' -> UPRE m'.

  Definition exit_kitSA (m : mem) : Prop := exit_cellsSA m /\ UPRE m
    /\ GzLocaleP.LOCALE_OK psegsAS m (Z_to_bv 64 RATP_A).

  Lemma exit_kitSA_frame : forall (m m' : mem), exit_kitSA m ->
    DrvAgree.magree psegsAS (fun a => exit_cell_addrSA a \/ UADDR a \/ locale_tlsSA a) m m' -> exit_kitSA m'.
  Proof.
    intros m m' (HC & HU & HL) AG. split; [|split].
    - apply (exit_cellsSA_frame m m' HC). eapply magree_weakenSA; [exact AG|]. intros a H; left; exact H.
    - apply (UPRE_frame m m' HU). eapply magree_weakenSA; [exact AG|]. intros a H; right; left; exact H.
    - eapply (LOCALE_OK_magreeSA _ m m' AG); [| exact HL]. intros a Ha. right. right. exact Ha.
  Qed.
End ExitKitSA.
