(** * GzInst.GzStrerrorP — R0's [strerror_spec] (GzR/GzReadCallsG) on the plain gzio image, for any model whose
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    [gstrerror] is GzStrerrorW's [gm_strerrorW] (g-residue,     (v), 2026-11-02).

    strerror at 0x25784 (musl 1.2's [strerror] / [__strerror_l], 13 instructions): [a1 := tp]; [e' := e] if [e]
    is below 132 as an unsigned word, else 0; [a1 := *(tp - 48)], the thread's [locale]; [a0 := 0x13224 +
    lhu(0x139cc + 2 e')]; [a1 := *(a1 + 40)], its [cat[LC_MESSAGES]]; then [j 0x25c80], [j 0x25c7c] and [ret]:
    musl's dummy [__lctrans_impl], which returns a0 and ignores a1.  No store, no stack; a0 / a1 / a2 change.
    The env is abstract; what the walk reads of it are Section hypotheses:
    - [env_mem_inv]: the memory invariant (the rodata texts and the index table are the image's);
    - [env_tp]: tp is RATP = 0x40b58;
    - [env_loc]: the locale cell at tp - 48 = 0x40b28 holds 0x40e68, [libc.global_locale] (start-up's td_cells);
      [genv] does not pin it, so the W instance's env must (       's genvW);
    - [frame_refl]: a call that writes nothing frames its caller.
    [cat[LC_MESSAGES]] at 0x40e90 is in the image's .bss, so the image backs it whatever the overlay holds
    ([rd_loc]).  The index load is at a symbolic address, which the stepper does not take, so the walk splits [e]
    into its 131 table values after the index's address is formed ([e] >= 132 reads entry 0).  [strerr_post]
    checks every entry's text, NUL and strlen slack against the image ([str_all], by [vm_compute]).
    [gz_strerror_ok] holds for every [strerror_stack]: strerror uses no stack. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool String Ascii.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadCallsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** The bytes after a text's NUL up to the next 8-byte boundary, as the image holds them. *)
Definition sl_at (A : Z) : list byte :=
  match image_bytes usegs A (Z.to_nat ((- A) mod 8)) with Some bs => bs | None => [] end.

(** Entry [k]: its offset in range, its text and NUL in rodata, and the slack after the NUL. *)
Definition str_ok_b (k : nat) : bool :=
  let M0 := GZ_ERRMSGSTR + nth k gm_strerr_off 0 in
  let t := gm_strerrorW (Z.of_nat k) in
  let E0 := M0 + zlen t + 1 in
  (0 <=? nth k gm_strerr_off 0) && (nth k gm_strerr_off 0 <=? 2000)
  && ro_bytes_b usegs M0 (gz_bytes (t ++ [0])) && ro_bytes_b usegs E0 (sl_at E0)
  && (Z.of_nat (List.length (sl_at E0)) =? (- E0) mod 8).

Lemma str_all : forallb str_ok_b (seq 0 132) = true.
Proof. vm_compute. reflexivity. Qed.

(** [cat[LC_MESSAGES]] (0x40e90 .. 0x40e98) lies in the image. *)
Lemma rd_bss : forall i, (i < 8)%nat -> seg_rom usegs (wa ((symaddr (Symbols.Ubsan.s___libc + 0x60)%Z) + Z.of_nat i)) <> None.
Proof.
  intros i Hi. do 8 (destruct i as [|i]; [vm_compute; discriminate|]). lia.
Qed.

(** A read of [n] bytes the image backs succeeds, whatever the overlay holds. *)
Lemma rdn_some : forall (m : mem) n a, (forall i, (i < n)%nat -> seg_rom usegs (wa (a + Z.of_nat i)) <> None) ->
  exists bs, rdn usegs m (wa a) n = Some bs.
Proof.
  intros m n. induction n as [|n IH]; intros a H; [exists []; reflexivity|].
  cbn [rdn]. destruct (match m (wa a) with Some b => Some b | None => seg_rom usegs (wa a) end) as [b|] eqn:E.
  - rewrite wa_succ. destruct (IH (a + 1)) as (bs & Hbs).
    { intros i Hi. replace (a + 1 + Z.of_nat i) with (a + Z.of_nat (S i)) by lia. apply H. lia. }
    rewrite Hbs. exists (b :: bs). reflexivity.
  - exfalso. destruct (m (wa a)); [discriminate|]. apply (H 0%nat); [lia|]. rewrite Z.add_0_r. exact E.
Qed.

Lemma rd_loc : forall m, exists bs, ov_read_bytes usegs m (wa (symaddr (Symbols.Ubsan.s___libc + 0x60)%Z)) 8 = Some bs.
Proof. intros m. rewrite ov_rdn. exact (rdn_some m 8 (symaddr (Symbols.Ubsan.s___libc + 0x60)%Z) rd_bss). Qed.

Lemma gm_strerrorW_big : forall e, GZ_NERR <= e -> gm_strerrorW e = gm_strerrorW 0.
Proof.
  intros e H. unfold gm_strerrorW, err_ix, GZ_NERR in *.
  replace (e <? 132) with false by (symmetry; apply Z.ltb_ge; lia). rewrite andb_false_r. reflexivity.
Qed.

(** R0's post for table entry [e]. *)
Lemma strerr_post : forall m e, mem_inv usegs m -> 0 <= e < GZ_NERR ->
  let M0 := GZ_ERRMSGSTR + nth (Z.to_nat e) gm_strerr_off 0 in
  cstr usegs m M0 (gm_strerrorW e) /\ ro_bytes usegs M0 (gz_bytes (gm_strerrorW e ++ [0]))
  /\ zlen (gm_strerrorW e) <= 46
  /\ exists sl, ro_bytes usegs (M0 + zlen (gm_strerrorW e) + 1) sl
       /\ (- (M0 + zlen (gm_strerrorW e) + 1)) mod 8 <= Z.of_nat (List.length sl)
       /\ M0 + zlen (gm_strerrorW e) + 1 + Z.of_nat (List.length sl) <= 2 ^ 64.
Proof.
  intros m e MI He M0. unfold GZ_NERR in He.
  pose proof (proj1 (forallb_forall _ _) str_all (Z.to_nat e) ltac:(apply in_seq; lia)) as K.
  unfold str_ok_b in K. rewrite Z2Nat.id in K by lia.
  apply andb_prop in K as [K K5]. apply andb_prop in K as [K K4]. apply andb_prop in K as [K K3].
  apply andb_prop in K as [K1 K2].
  apply Z.leb_le in K1. apply Z.leb_le in K2. apply Z.eqb_eq in K5.
  apply ro_bytes_b_sound in K3. apply ro_bytes_b_sound in K4.
  pose proof (gm_strerrorW_len e) as L. pose proof (gm_strerrorW_bytes e) as B.
  assert (Hlen : Z.of_nat (List.length (gz_bytes (gm_strerrorW e ++ [0]))) = zlen (gm_strerrorW e) + 1)
    by (unfold gz_bytes, zlen; rewrite length_map, length_app; cbn [List.length]; lia).
  assert (Z0 : 0 <= zlen (gm_strerrorW e)) by (unfold zlen; lia).
  subst M0. unfold GZ_ERRMSGSTR in *.
  split; [split; [apply ro_bytes_at; [exact MI | lia | lia | exact K3] | exact B]|].
  split; [exact K3|]. split; [exact L|].
  eexists. split; [exact K4|]. split; [lia|].
  pose proof (Z.mod_pos_bound (- ((symaddr Symbols.Ubsan.s_errmsgstr) + nth (Z.to_nat e) gm_strerr_off 0 + zlen (gm_strerrorW e) + 1)) 8
                ltac:(lia)). lia.
Qed.

Section StrerrorW.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gstr : forall e, gstrerror gops e = gm_strerrorW e.
Variable strerror_stack : Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Hypothesis frame_refl : forall c s m sp X, frame c s s m m sp X.
Hypothesis env_mem_inv : forall c s m O sp tp lo, env c s m O sp tp lo -> mem_inv usegs m.
(** tp = RATP *)
Hypothesis env_tp : forall c s m O sp tp lo, env c s m O sp tp lo -> tp = wz (symaddr (Symbols.Ubsan.s_builtin_tls + 0xc8)%Z).
(** the thread's locale (tp - 48) is libc.global_locale *)
Hypothesis env_loc : forall c s m O sp tp lo, env c s m O sp tp lo -> rw_cells usegs m (symaddr (Symbols.Ubsan.s_builtin_tls + 0x98)%Z) [C8 (wz (symaddr (Symbols.Ubsan.s___libc + 0x38)%Z))].

(** From the return: gz_post with nothing written, then the text's facts for entry [k]. *)
Local Ltac ret_post m MI Henv Hfc :=
  apply evt_done; unfold gz_post; do 18 eexists; split; [reflexivity|];
  split; [exact Hfc|]; split; [exact Henv|]; split; [apply frame_refl|];
  split; [intros x _; split; [reflexivity | auto]|];
  rewrite gstr;
  lazymatch goal with
  | |- context [gm_strerrorW ?k] =>
      exists (GZ_ERRMSGSTR + nth (Z.to_nat k) gm_strerr_off 0);
      split; [f_equal; vm_compute; reflexivity|];
      exact (strerr_post m k MI ltac:(unfold GZ_NERR; lia))
  end.

Theorem gz_strerror_ok : strerror_spec usegs gops strerror_stack env frame.
Proof using gret_mret gstr frame_refl env_mem_inv env_tp env_loc.
  unfold strerror_spec, call_contract. intros O Kx e He.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Ha0 Hlo Hsp Hfc.
  rewrite gret_mret. apply implM_ret. subst a0. unfold GZC_STRERROR.
  pose proof (env_mem_inv _ _ _ _ _ _ _ Henv) as MI.
  pose proof (env_tp _ _ _ _ _ _ _ Henv) as ETP. subst tp.
  pose proof (env_loc _ _ _ _ _ _ _ Henv) as LOC.
  destruct (rd_loc m) as (bs8 & HR8).
  zstep. zstep.
  destruct (Z.lt_ge_cases e 132) as [E1|E1].
  - (* e' = e: the index's address 0x139cc + 2 e, then one walk per table value *)
    rewrite (proj2 (Z.ltb_lt e 132) E1). cbn [Z.b2z].
    zstep. zstep. zstep. zstep. zstep. zstep.
    replace (Z.shiftl (Z.land 18446744073709551615 e) 1) with (2 * e)
      by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_comm, Z.land_ones by lia;
          rewrite Z.mod_small by lia; rewrite Z.shiftl_mul_pow2 by lia; lia).
    zstep. clear LOC.
    assert (HE : In e (map Z.of_nat (seq 1 131)))
      by (apply in_map_iff; exists (Z.to_nat e); split; [lia | apply in_seq; lia]).
    vm_compute in HE.
    repeat (destruct HE as [<-|HE];
            [zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; ret_post m MI Henv Hfc|]).
    destruct HE.
  - (* e' = 0 *)
    rewrite (proj2 (Z.ltb_ge e 132) E1). cbn [Z.b2z].
    zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite Z.land_0_l. change (Z.shiftl 0 1) with 0.
    zstep. clear LOC.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv|]. split; [apply frame_refl|].
    split; [intros x _; split; [reflexivity | auto]|].
    rewrite gstr, (gm_strerrorW_big e ltac:(unfold GZ_NERR; lia)).
    exists (GZ_ERRMSGSTR + nth (Z.to_nat 0) gm_strerr_off 0).
    split; [f_equal; vm_compute; reflexivity|].
    exact (strerr_post m 0 MI ltac:(unfold GZ_NERR; lia)).
Qed.
End StrerrorW.
