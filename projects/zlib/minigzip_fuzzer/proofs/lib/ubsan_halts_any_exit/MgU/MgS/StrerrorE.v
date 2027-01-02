(** * MgS.StrerrorE —         (minigzip S2, 2026-11-03): musl's strerror (0x25784) as a plain machine walk, for
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    perror, and the facts perror needs about its text.

    [GzInst.GzStrerrorP] proves strerror in the gz [call_contract] shape; this is the same walk (zstep, the
    131-way split of the index load) at [evt] level: tp = RATP, the locale cell at tp - 48 holds
    libc.global_locale, any [e] in the signed 64-bit range (a0 = wz e); the text is entry [err_ix e]
    ([GzStrerrorW]), its address [GZ_ERRMSGSTR + gm_strerr_offW e]; a1 / a2 change, memory does not.
    [strerr_text]: the text's bytes, NUL and strlen's slack in memory ([MgU.GzInst.GzStrerrorP.strerr_post]);
    [gm_strerrorW_nonempty], [gm_strerr_offW_range]: every text is non-empty and lies in rodata. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool String Ascii.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzStrerrorP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition strerror_post (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (e : Z) : machine_state -> Prop :=
  fun ms' => exists (a0 a1 a2 : word),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom usegs)
    /\ a0 = wz (GZ_ERRMSGSTR + gm_strerr_offW e).

Lemma strerror_evt : forall (ra sp gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (e : Z),
  mem_inv usegs m -> rw_cells usegs m (symaddr (Symbols.Ubsan.s_builtin_tls + 0x98)%Z) [C8 (wz (symaddr (Symbols.Ubsan.s___libc + 0x38)%Z))] -> - 2 ^ 63 <= e < 2 ^ 63 ->
  evt usegs (strerror_post ra sp gp (wz (symaddr (Symbols.Ubsan.s_builtin_tls + 0xc8)%Z)) t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                           F fc m e)
    (MS (mkR ra sp gp (wz (symaddr (Symbols.Ubsan.s_builtin_tls + 0xc8)%Z)) t0 t1 t2 s0 s1 (wz e) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr Symbols.Ubsan.s_strerror)) fc None m (seg_rom usegs)).
Proof.
  intros until e. intros MI LOC He.
  destruct (rd_loc m) as (bs8 & HR8).
  zstep. zstep.
  destruct (Z.lt_ge_cases e 0) as [En|En].
  { assert (EM : e mod 18446744073709551616 = e + 18446744073709551616)
      by (symmetry; apply (Z.mod_unique e 18446744073709551616 (-1)); lia).
    rewrite EM. replace (e + 18446744073709551616 <? 132) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z].
    zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite ?Z.land_0_l. change (Z.shiftl 0 1) with 0.
    zstep. clear LOC.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. do 3 eexists. split; [reflexivity|].
    unfold gm_strerr_offW, err_ix. replace (0 <=? e) with false by (symmetry; apply Z.leb_gt; lia).
    cbn [andb]. f_equal; vm_compute; reflexivity. }
  rewrite (Z.mod_small e) by lia.
  destruct (Z.lt_ge_cases e 132) as [E1|E1].
  - rewrite (proj2 (Z.ltb_lt e 132) E1). cbn [Z.b2z].
    zstep. zstep. zstep. zstep. zstep. zstep.
    replace (Z.shiftl (Z.land 18446744073709551615 e) 1) with (2 * e)
      by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_comm, Z.land_ones by lia;
          rewrite Z.mod_small by lia; rewrite Z.shiftl_mul_pow2 by lia; lia).
    zstep. clear LOC.
    assert (HE : In e (map Z.of_nat (seq 0 132)))
      by (apply in_map_iff; exists (Z.to_nat e); split; [lia | apply in_seq; lia]).
    vm_compute in HE.
    repeat (destruct HE as [<-|HE];
            [zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep;
             apply evt_done; do 3 eexists; split; [reflexivity| f_equal; vm_compute; reflexivity]|]).
    destruct HE.
  - rewrite (proj2 (Z.ltb_ge e 132) E1). cbn [Z.b2z].
    zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite ?Z.land_0_l. change (Z.shiftl 0 1) with 0.
    zstep. clear LOC.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. do 3 eexists. split; [reflexivity|].
    unfold gm_strerr_offW, err_ix, GZ_NERR. replace (e <? 132) with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite andb_false_r. f_equal; vm_compute; reflexivity.
Qed.

Lemma err_ix_idem : forall e, err_ix (err_ix e) = err_ix e.
Proof. intros e. apply err_ix_small. apply err_ix_range. Qed.

Lemma gm_strerrorW_ix : forall e, gm_strerrorW (err_ix e) = gm_strerrorW e.
Proof. intros e. unfold gm_strerrorW. rewrite err_ix_idem. reflexivity. Qed.

Lemma gm_strerrorW_nonempty : forall e, 0 < zlen (gm_strerrorW e).
Proof.
  intros e. unfold gm_strerrorW.
  assert (H : forallb (fun s => 0 <? zlen (zs_of s)) gm_strerr_txt = true) by (vm_compute; reflexivity).
  pose proof (err_ix_range e) as R. unfold GZ_NERR in R.
  rewrite forallb_forall in H. apply Z.ltb_lt. apply H. apply nth_In.
  assert (L : List.length gm_strerr_txt = 132%nat) by reflexivity. lia.
Qed.

Lemma gm_strerr_offW_range : forall e, 0 <= gm_strerr_offW e <= 2000.
Proof.
  intros e. unfold gm_strerr_offW.
  assert (H : forallb (fun o => (0 <=? o) && (o <=? 2000)) gm_strerr_off = true) by (vm_compute; reflexivity).
  pose proof (err_ix_range e) as R. unfold GZ_NERR in R.
  rewrite forallb_forall in H. specialize (H (nth (Z.to_nat (err_ix e)) gm_strerr_off 0)).
  rewrite andb_true_iff, Z.leb_le, Z.leb_le in H. apply H. apply nth_In.
  assert (L : List.length gm_strerr_off = 132%nat) by reflexivity. lia.
Qed.

(** strerror's text for errno [e] in memory: its bytes, a NUL, and strlen's slack to the next 8-byte boundary. *)
Lemma strerr_text : forall m e, mem_inv usegs m ->
  exists sl, bytes_at usegs m (GZ_ERRMSGSTR + gm_strerr_offW e) (gz_bytes (gm_strerrorW e) ++ Z_to_bv 8 0 :: sl)
             /\ (- (GZ_ERRMSGSTR + gm_strerr_offW e + zlen (gm_strerrorW e) + 1)) mod 8 <= Z.of_nat (List.length sl).
Proof.
  intros m e MI.
  pose proof (strerr_post m (err_ix e) MI (err_ix_range e)) as (_ & RO & _ & sl & RS & PAD & BND).
  cbv zeta in RO, RS, PAD, BND.
  rewrite gm_strerrorW_ix in RO, RS, PAD, BND.
  change (nth (Z.to_nat (err_ix e)) gm_strerr_off 0) with (gm_strerr_offW e) in RO, RS, PAD, BND.
  pose proof (gm_strerr_offW_range e) as OR. unfold GZ_ERRMSGSTR in *.
  assert (LB : Z.of_nat (List.length (gz_bytes (gm_strerrorW e ++ [0]))) = zlen (gm_strerrorW e) + 1)
    by (unfold gz_bytes, zlen; rewrite length_map, length_app; cbn [List.length]; lia).
  exists sl. split; [| exact PAD].
  replace (gz_bytes (gm_strerrorW e) ++ Z_to_bv 8 0 :: sl) with (gz_bytes (gm_strerrorW e ++ [0]) ++ sl)
    by (unfold gz_bytes; rewrite map_app, <- app_assoc; reflexivity).
  apply bytes_at_app. split.
  - apply ro_bytes_at; [exact MI | lia | lia | exact RO].
  - rewrite LB, Z.add_assoc. apply ro_bytes_at; [exact MI | lia | lia | exact RS].
Qed.
