(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry P4 (          ): W5B/A/Zg_adler32A.v from live:BOBB/Zg_adler32A.v, source md5                                 , moved md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* reloc-p4gzb ad6635275341db4d9e8246fd2f111e52 *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZChkArith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZChkAdl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.AdlerModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Zg_adler32_loops.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Zg_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zg_adler32_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zg_adler32_loopsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)


(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Notation wz := (Z_to_bv 64).

Definition PA_AZ_NMAX : Z := 0x951d0.
Definition PA_AZ_NXIT : Z := 0x9559c.
Definition PA_AZ_SHORT : Z := 0x950c8.
Definition PA_AZ_SBYTES : Z := 0x950d4.
Definition PA_AZ_SCOMB : Z := 0x95540.
Definition PA_AZ_MID : Z := 0x955a8.
Definition NB : nat := 347 * 16.

Definition az_frameN (j0 j40 j48 j56 j64 : list byte) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  CB 8 j0 :: C8 (wz 65521) :: C8 (wz 5552) :: C8 (wz 18446744073709546064) :: C8 (wz AZ_AUIPC) :: CB 8 j40 :: CB 8 j48 :: CB 8 j56 :: CB 8 j64
  :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Definition az_frameI (j1 j2 j64 : list byte) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  CB 32 j1 :: C8 (wz AZ_AUIPC) :: CB 24 j2 :: CB 8 j64 :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Lemma az_frameN_recast : forall (m : mem) A j0 (v40 v48 v56 v64 : word) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra,
  rw_cells bosegs m A (CB 8 j0 :: C8 (wz 65521) :: C8 (wz 5552) :: C8 (wz 18446744073709546064) :: C8 (wz AZ_AUIPC) :: C8 v40 :: C8 v48 :: C8 v56 :: C8 v64
                      :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells bosegs m A (az_frameN j0 (le8 v40) (le8 v48) (le8 v56) (le8 v64) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
Proof.
  intros. pose proof (proj1 (proj1 H)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as (L0 & _).
  apply (rw_cells_recast m A _ _ H); [| reflexivity].
  cbn [cells_wf cell_wf ad_saved az_frameN]. rewrite !length_le8. repeat split; first [exact L0 | reflexivity | exact I].
Qed.

Lemma az_frameN_I : forall (m : mem) A j0 j40 j48 j56 j64 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra,
  rw_cells bosegs m A (az_frameN j0 j40 j48 j56 j64 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells bosegs m A (az_frameI (j0 ++ le8 (wz 65521) ++ le8 (wz 5552) ++ le8 (wz 18446744073709546064) ++ []) (j40 ++ j48 ++ j56 ++ []) j64
                        s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
Proof.
  intros. unfold az_frameN, az_frameI in *.
  pose proof (rw_cells_merge bosegs m A [] [CB 8 j0; C8 (wz 65521); C8 (wz 5552); C8 (wz 18446744073709546064)]
                (C8 (wz AZ_AUIPC) :: CB 8 j40 :: CB 8 j48 :: CB 8 j56 :: CB 8 j64 :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) H) as M.
  cbn [app cells_size csize Nat.add] in M.
  pose proof (rw_cells_merge bosegs m A [CB 32 (cells_bytes [CB 8 j0; C8 (wz 65521); C8 (wz 5552); C8 (wz 18446744073709546064)]); C8 (wz AZ_AUIPC)]
                [CB 8 j40; CB 8 j48; CB 8 j56] (CB 8 j64 :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) M) as M2.
  cbn [app cells_size csize Nat.add] in M2. cbn [cells_bytes cbytes app] in M2 |- *. exact M2.
Qed.

Lemma az_frameI_M : forall (m : mem) A j1 j2 j64 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra,
  rw_cells bosegs m A (az_frameI j1 j2 j64 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells bosegs m A (az_frameM j1 (j2 ++ j64 ++ []) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
Proof.
  intros. unfold az_frameI, az_frameM in *.
  pose proof (rw_cells_merge bosegs m A [CB 32 j1; C8 (wz AZ_AUIPC)] [CB 24 j2; CB 8 j64] (ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) H) as M.
  cbn [app cells_size cells_bytes csize cbytes Nat.add] in M |- *. exact M.
Qed.

Ltac with_mem tac := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => tac mm end.

Lemma az_nmaxA : forall (K : nat) (d : list byte) (sp B ofs a b n lo : Z) (j0 j40 j48 j56 j64 : list byte)
    (x1 gp tp x8 x9 x10 x13 x16 x18 x19 x20 x21 x22 x23 x24 x27 x29 x30 x31 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  rw_cells bosegs m (sp + -176) (az_frameN j0 j40 j48 j56 j64 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk bosegs m lo (sp + -176) -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  bytes_at bosegs m (B + ofs) d -> acc bosegs m (B + ofs) n ->
  (1 <= K)%nat -> 5552 * Z.of_nat K <= n -> Z.of_nat (length d) = n -> n < 5552 * Z.of_nat K + 5552 -> n < 2^32 ->
  0 <= B -> 0 <= ofs -> B + ofs + n < 2^47 -> (B + ofs + n <= lo \/ sp <= B + ofs) ->
  0 <= a < 2^16 -> 0 <= b < 2^16 -> mem_inv bosegs m ->
  evt bosegs (fun ms' => exists a' b' (j40' j48' j56' j64' : list byte) (x1' x8' x9' x10' x13' x16' x18' x19' x20' x21' x22' x23' x24' x27' x29' x30' x31' : word) m',
      a' mod ABASE = fst (adl_raw (bZ (firstn (K * NB) d)) a b) mod ABASE /\
      b' mod ABASE = snd (adl_raw (bZ (firstn (K * NB) d)) a b) mod ABASE /\
      0 <= a' < ABASE /\ 0 <= b' < ABASE /\
      ms' = MS (mkR x1' (wz (sp + -176)) gp tp (wz SHB) (wz (n - 5552 * Z.of_nat K)) (wz (B + ofs + 5552 * Z.of_nat K)) x8' x9' x10' (wz B)
                   (wz (B + ofs + 5552 * Z.of_nat K)) x13' (wz (ofs + 5552 * Z.of_nat K)) (wz b') x16' (wz a')
                   x18' x19' x20' x21' x22' x23' x24' (wz (-16)) (wz (-17)) x27' (wz 5552) x29' x30' x31')
               F (wz PA_AZ_NXIT) fc None m' (seg_rom bosegs) /\
      rw_cells bosegs m' (sp + -176) (az_frameN j0 j40' j48' j56' j64' s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) /\
      stk bosegs m' lo (sp + -176) /\ mem_inv bosegs m' /\ munch [(sp - 176, sp)] m m' /\ wmono bosegs m m' /\
      bytes_at bosegs m' (B + ofs) d /\ acc bosegs m' (B + ofs) n)
    (MS (mkR x1 (wz (sp + -176)) gp tp (wz SHB) (wz n) (wz (B + ofs)) x8 x9 x10 (wz B) (wz (B + ofs)) x13 (wz ofs) (wz b) x16 (wz a)
             x18 x19 x20 x21 x22 x23 x24 (wz (-16)) (wz (-17)) x27 (wz 5552) x29 x30 x31)
        F (wz PA_AZ_NMAX) fc None m (seg_rom bosegs)).
Proof.
  induction K as [|K IH]; intros until m;
    intros FR ST LO LOS SPH BY ACC HK Hlo Hn Hhi Hn32 HB Hofs Hl SEP Ha Hb MI; [lia|].
  rewrite Nat2Z.inj_succ in *. unfold az_frameN, ad_saved, AZ_AUIPC in FR.
  assert (LEN : (NB <= length d)%nat) by (unfold NB; lia).
  pose proof ST as (STa & STb & _).
  assert (EU : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(sp - 176, sp)] m) as MU. pose proof (wmono_refl bosegs m) as WM.

  assert (DJ : disjoint_from [(sp - 176, sp)] (B + ofs) (Z.of_nat (length d))) by (cbn [disjoint_from]; split; [lia| exact I]).
  assert (SHL : shad (B + ofs + n) < sp - 176) by (unfold shad, SHB; lia).
  unfold PA_AZ_NMAX, SHB in *.

  zs. zs. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. zs. zs.
  try replace (wz (n + 18446744073709546064)) with (wz (n - 5552)) by (exact (eq_sym (P.Zg_adler32.wz_add_neg n 5552))).
  try replace (wz (n + -5552)) with (wz (n - 5552)) by (f_equal; lia).
  zs. zs. zs. zs. zs. zs. zs.

  with_mem ltac:(fun m2 => assert (ACC2 : acc bosegs m2 (B + ofs) n)
    by (eapply (acc_transport1 _ _ m m2); [exact ACC | exact MU | lia | lia | exact SHL])).
  clear ACC.
  pose proof BY as BY2. rewrite <- (firstn_skipn NB d) in BY2. apply bytes_at_app in BY2. destruct BY2 as [_ BY2].
  rewrite length_firstn in BY2. replace (Z.of_nat (Init.Nat.min NB (length d))) with 5552 in BY2 by (unfold NB in *; lia).
  replace (B + ofs + 5552) with (B + (ofs + 5552)) in BY2 by lia.

  eapply evt_cut.
  { eapply evt_eq; [| eapply (az_in16A 347 d) with (B := B) (ofs := ofs) (a := a) (b := b);
      [exact BY | eapply acc_sub; [exact ACC2 | lia | lia] | lia | unfold NB in LEN; lia | lia | lia | exact MI]].
    unfold SHB. change (Z.of_nat 347) with 347. zreg_eq. }
  intros ms' (x7' & x8' & x9' & x10' & x12' & x13' & x14' & x18' & x19' & x20' & x21' & x22' & x23' & x24' & x27' & x28' & x29' & x30' & x31' & ->).
  fold NB.
  destruct (P.Zg_adler32_loops.adl_bnd (firstn NB d) a b (2^16) (2^16) 5552 ltac:(lia) ltac:(lia) ltac:(rewrite length_firstn; unfold NB; lia)) as [B1 B2].
  set (A1 := fst (adl_raw (bZ (firstn NB d)) a b)) in *. set (B1v := snd (adl_raw (bZ (firstn NB d)) a b)) in *.
  assert (R1 : 0 <= A1 < RLIM) by (unfold RLIM; lia). assert (R2 : 0 <= B1v < RLIM) by (unfold RLIM; lia).
  pose proof (RQ_bound A1 R1) as Qa. pose proof (RQ_bound B1v R2) as Qb.
  pose proof (RH_bound A1 R1) as Ha2. pose proof (RH_bound B1v R2) as Hb2.
  pose proof (RT_bound A1 R1) as Ta. pose proof (RT_bound B1v R2) as Tb.
  unfold RT, RH, RD, RQ, AMAGIC_IMAGE in Qa, Qb, Ha2, Hb2, Ta, Tb.
  change (988065 * 4294967296 + 221234637) with 4223091239536077 in Qa, Qb, Ha2, Hb2, Ta, Tb. unfold RLIM in R1, R2.

  unfold PA_AZ_NBODY. with_mem ltac:(fun m2 => lazymatch goal with H : mem_inv bosegs m2 |- _ => az_magicA H end).
  zs_to 0x951cc.
  rewrite ?Z.add_opp_r. fold (P.Zg_adler32_loops.azq A1) (P.Zg_adler32_loops.azq B1v).
  rewrite ?az_red3, ?P.Zg_adler32_loops.az_red1, ?P.Zg_adler32_loops.az_red2 by (unfold RLIM; lia).
  pose proof (Z.mod_pos_bound A1 ABASE ltac:(unfold ABASE; lia)) as Ma. pose proof (Z.mod_pos_bound B1v ABASE ltac:(unfold ABASE; lia)) as Mb.
  assert (AB : ABASE = 65521) by reflexivity.
  lazymatch goal with H : rw_cells bosegs _ (sp + -176) _ |- _ => apply az_frameN_recast in H end.
  zs. if_cases Kc; br_norm Kc; rewrite Z.shiftr_div_pow2 in Kc by lia; change (2 ^ 4) with 16 in Kc.
  -
    destruct (Nat.eq_dec K 0) as [->|NZ]; [|exfalso; lia]. unfold PA_AZ_NXIT.
    with_mem ltac:(fun m2 => apply evt_done; exists (A1 mod ABASE); exists (B1v mod ABASE); exn_21; apply (ex_intro _ m2)).
    rewrite Nat.mul_1_l. subst A1 B1v.
    split; [apply Z.mod_mod; unfold ABASE; lia|]. split; [apply Z.mod_mod; unfold ABASE; lia|].
    split; [exact Ma|]. split; [exact Mb|]. split; [zreg_eq|].
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [exact BY| exact ACC2].
  -
    destruct (Nat.eq_dec K 0) as [->|NZ]; [exfalso; lia|].
    eapply evt_mono.
    { eapply evt_eq; [| eapply (IH (skipn NB d)) with (ofs := ofs + 5552) (n := n - 5552) (a := A1 mod ABASE) (b := B1v mod ABASE);
        try first [eassumption | exact BY2 | eapply acc_sub; [exact ACC2 | lia | lia] | lia | rewrite length_skipn; unfold NB in *; lia] ].
      zreg_eq. }
    cbv beta. intros ms' (a'' & b'' & j40'' & j48'' & j56'' & j64'' & x1'' & x8'' & x9'' & x10'' & x13'' & x16'' & x18'' & x19'' & x20'' & x21'' & x22'' & x23'' & x24'' & x27'' & x29'' & x30'' & x31'' & m'' & E1 & E2 & R3 & R4 & -> & FR' & ST' & MI' & MU' & WM' & BY' & ACC').
    exists a'', b''. exn_21. exists m''.
    change (S K * NB)%nat with (NB + K * NB)%nat. rewrite firstn_split, P.Zg_adler32_loops.bZ_app, adl_raw_app'. subst A1 B1v.
    destruct (adl_raw_congr (bZ (firstn (K * NB) (skipn NB d)))
                (fst (adl_raw (bZ (firstn NB d)) a b) mod ABASE) (snd (adl_raw (bZ (firstn NB d)) a b) mod ABASE)
                (fst (adl_raw (bZ (firstn NB d)) a b)) (snd (adl_raw (bZ (firstn NB d)) a b))
                ltac:(apply Z.mod_mod; unfold ABASE; lia) ltac:(apply Z.mod_mod; unfold ABASE; lia)) as [C1 C2].
    split; [rewrite E1; exact C1|]. split; [rewrite E2; exact C2|]. split; [exact R3|]. split; [exact R4|].
    split; [zreg_eq|]. split; [exact FR'|]. split; [exact ST'|]. split; [exact MI'|].
    split; [eapply munch_trans; [eassumption| exact MU']|]. split; [eapply wmono_trans; [eassumption| exact WM']|].
    clear Qa Qb Ha2 Hb2 Ta Tb Ma Mb C1 C2 E1 E2 Kc.
    split.
    + lazymatch type of MU' with munch _ ?m2 _ =>
        exact (bytes_at_transport bosegs [(sp - 176, sp)] m2 m'' _ _ BY MU' DJ) end.
    + lazymatch type of MU' with munch _ ?m2 _ =>
        eapply (acc_transport1 _ _ m2 m''); [exact ACC2 | exact MU' | lia | lia | exact SHL] end.
Qed.

Lemma az_sbytesA : forall (d : list byte) (x1 sp' gp tp x7 x8 x9 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (p a b : Z),
  bytes_at bosegs m p d -> acc bosegs m p (Z.of_nat (length d)) -> d <> [] -> 0 <= p -> p + Z.of_nat (length d) < 2^47 -> mem_inv bosegs m ->
  evt bosegs (fun ms' => exists x13' x14',
      ms' = MS (mkR x1 sp' gp tp (wz SHB) (wz 0) x7 x8 x9 (wz (p + Z.of_nat (length d))) (wz (p + Z.of_nat (length d))) (wz (-1)) x13' x14'
                   (wz (snd (adl_raw (bZ d) a b))) x16 (wz (fst (adl_raw (bZ d) a b)))
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PA_AZ_SCOMB) fc None m (seg_rom bosegs))
    (MS (mkR x1 sp' gp tp (wz SHB) (wz (Z.of_nat (length d))) x7 x8 x9 (wz p) (wz p) (wz (-1)) x13 x14 (wz b) x16 (wz a)
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_SBYTES) fc None m (seg_rom bosegs)).
Proof.
  induction d as [|c d IH]; intros until b; intros BY ACC NE Hp Hl MI; [congruence|].
  cbn [length] in Hl, ACC, BY |- *. rewrite Nat2Z.inj_succ in *. unfold SHB in *.
  pose proof (bv_unsigned_in_range 8 c) as RC. change (bv_modulus 8) with 256 in RC.
  assert (BY' : bytes_at bosegs m (p + 1) d).
  { change (c :: d) with ([c] ++ d) in BY. apply bytes_at_app in BY. exact (proj2 BY). }
  pose proof (acc_sub bosegs m p _ (p + 1) (Z.of_nat (length d)) ACC ltac:(lia) ltac:(lia)) as ACC'.
  unfold PA_AZ_SBYTES. gE. az_sh1 ACC p RS OK BB.
  zs. zs. zs. clear RS. rewrite (sxb_small _) by lia. join 14 0x950e8; [zs; sh_cases OK; clear OK BB | clear OK BB ACC].
  az_rd BY p 0 Rd. zs. clear Rd BY. do 5 zs.
  try replace (wz (a + bv_unsigned c + b)) with (wz (b + (a + bv_unsigned c))) by (f_equal; lia).
  rewrite P.Zg_adler32_loops.bZ_cons, adl_raw_cons.
  destruct d as [|c2 d2].
  -
    cbn [length] in *. replace (Z.succ (Z.of_nat 0)) with 1 in * by reflexivity. zs. br_false. unfold PA_AZ_SCOMB. zs.
    apply evt_done. exn_2. cbn [bZ map adl_raw fst snd]. zreg_eq.
  - pose proof (Nat2Z.is_nonneg (length d2)) as L2. cbn [length] in *. rewrite !Nat2Z.inj_succ in *.
    zs. br_true.
    eapply evt_mono; [eapply evt_eq; [| eapply (IH x1 sp' gp tp) with (p := p + 1) (a := a + bv_unsigned c) (b := b + (a + bv_unsigned c));
      [exact BY' | exact ACC' | discriminate | lia | lia | exact MI]]; zreg_eq |].
    intros ms' (x13' & x14' & ->). exn_2. zreg_eq.
Qed.

Lemma az_scombA : forall (sp a b lo : Z) (j : list byte)
    (x1 gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 m : mem),
  rw_cells bosegs m (sp + -176) (CB 72 j :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk bosegs m lo (sp + -176) -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  0 <= a < 2 * ABASE -> 0 <= b < RLIM ->
  mem_inv bosegs m -> munch [(sp - 176, sp)] m0 m -> wmono bosegs m0 m ->
  evt bosegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z.lor ((b mod ABASE) * 2 ^ 16) (a mod ABASE)) lo m0)
    (MS (mkR x1 (wz (sp + -176)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (wz b) x16 (wz a) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_SCOMB) fc None m (seg_rom bosegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH Ha Hb MI MU WM.
  unfold PA_AZ_SCOMB, RLIM, ABASE in *. az_magicA MI.
  pose proof (RQ_bound b Hb) as Qb. pose proof (RH_bound b Hb) as Hb2. pose proof (RT_bound b Hb) as Tb.
  unfold RT, RH, RD, RQ, AMAGIC_IMAGE in Qb, Hb2, Tb.
  change (988065 * 4294967296 + 221234637) with 4223091239536077 in *.
  do 6 zs. do 4 zs. rewrite (P.Z_adler32.csub_mask a) by lia.
  do 8 zs. rewrite ?Z.add_opp_r. fold (P.Zg_adler32_loops.azq b). rewrite ?az_red3, ?P.Zg_adler32_loops.az_red1, ?P.Zg_adler32_loops.az_red2 by (unfold RLIM; lia).
  change (DeflateLz.adler_csub a) with (csub a). rewrite csub_mod by (unfold ABASE; lia). unfold ABASE.
  pose proof (Z.mod_pos_bound a 65521 ltac:(lia)) as Ma. pose proof (Z.mod_pos_bound b 65521 ltac:(lia)) as Mb.
  do 2 zs. rewrite P.Zg_adler32_loops.shl16_small by lia.
  zs. eapply az_epiA; eassumption.
Qed.

Lemma az_shortA : forall (d : list byte) (sp a b p lo : Z) (j : list byte)
    (x1 gp tp x7 x8 x9 x10 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 m : mem),
  rw_cells bosegs m (sp + -176) (CB 72 j :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk bosegs m lo (sp + -176) -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  bytes_at bosegs m p d -> acc bosegs m p (Z.of_nat (length d)) -> Z.of_nat (length d) <= 15 -> 0 <= p -> p + Z.of_nat (length d) < 2^47 ->
  0 <= a < 2^16 -> 0 <= b < 2^16 ->
  mem_inv bosegs m -> munch [(sp - 176, sp)] m0 m -> wmono bosegs m0 m ->
  evt bosegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               (Z.lor ((snd (adl_raw (bZ d) a b) mod ABASE) * 2 ^ 16) (fst (adl_raw (bZ d) a b) mod ABASE)) lo m0)
    (MS (mkR x1 (wz (sp + -176)) gp tp (wz SHB) (wz (Z.of_nat (length d))) x7 x8 x9 x10 (wz p) x12 x13 x14 (wz b) x16 (wz a)
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_SHORT) fc None m (seg_rom bosegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH BY ACC LE Hp Hl Ha Hb MI MU WM.
  destruct (P.Zg_adler32_loops.adl_bnd d a b (2^16) (2^16) 15 ltac:(lia) ltac:(lia) LE) as [B1 B2].
  unfold PA_AZ_SHORT. destruct d as [|c d].
  - cbn [length Z.of_nat]. zs. br_true. cbn [bZ map adl_raw fst snd].
    eapply az_scombA; first [exact FR | exact ST | exact MI | exact MU | exact WM | unfold ABASE, RLIM; lia].
  - pose proof (Nat2Z.is_nonneg (length d)) as L2. cbn [length] in LE, B1, B2, Hl |- *. rewrite ?Nat2Z.inj_succ in LE, B1, B2, Hl |- *.
    zs. br_false. zs. zs.
    eapply evt_cut.
    { eapply evt_eq; [| eapply (az_sbytesA (c :: d)); [exact BY | exact ACC | discriminate | lia | cbn [length]; lia | exact MI]]. zreg_eq. }
    intros ms' (x13' & x14' & ->).
    eapply az_scombA; first [exact FR | exact ST | exact MI | exact MU | exact WM | unfold ABASE, RLIM; cbn [length] in *; lia].
Qed.

Lemma az_midA : forall (d : list byte) (sp a b p lo : Z) (j1 j2 j64 : list byte)
    (x1 gp tp x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 m : mem),
  rw_cells bosegs m (sp + -176) (az_frameI j1 j2 j64 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk bosegs m lo (sp + -176) -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  bytes_at bosegs m p d -> acc bosegs m p (Z.of_nat (length d)) -> 16 <= Z.of_nat (length d) < 5552 -> 0 <= p -> p + Z.of_nat (length d) < 2^47 ->
  (p + Z.of_nat (length d) <= lo \/ sp <= p) ->
  0 <= a < 2^16 -> 0 <= b < 2^16 ->
  mem_inv bosegs m -> munch [(sp - 176, sp)] m0 m -> wmono bosegs m0 m ->
  evt bosegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               (Z.lor ((snd (adl_raw (bZ d) a b) mod ABASE) * 2 ^ 16) (fst (adl_raw (bZ d) a b) mod ABASE)) lo m0)
    (MS (mkR x1 (wz (sp + -176)) gp tp (wz SHB) (wz (Z.of_nat (length d))) (wz p) x8 x9 x10 x11 x12 x13 x14 (wz b) x16 (wz a)
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_MID) fc None m (seg_rom bosegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH BY ACC LE Hp Hl SEP Ha Hb MI MU WM.
  set (n := Z.of_nat (length d)) in *. set (q := Z.to_nat (n / 16)).
  assert (Hq : Z.of_nat q = n / 16) by (subst q; rewrite Z2Nat.id; [reflexivity|]; apply Z.div_pos; lia).
  assert (Hq2 : 16 * Z.of_nat q <= n < 16 * Z.of_nat q + 16) by (rewrite Hq; lia).
  assert (Hq1 : (1 <= q)%nat) by lia.
  pose proof ST as (STa & STb & _).
  assert (EU : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(sp - 176, sp)] m) as MUm.
  assert (DJ : disjoint_from [(sp - 176, sp)] p (Z.of_nat (length d))) by (cbn [disjoint_from]; split; [lia| exact I]).
  assert (SHL : shad (p + n) < sp - 176) by (unfold shad, SHB; lia).
  unfold az_frameI, ad_saved, AZ_AUIPC in FR.
  unfold PA_AZ_MID, SHB in *. zs. zs. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. zs. zs. zs. zs. zs.

  with_mem ltac:(fun m2 =>
    assert (ACC2 : acc bosegs m2 p n) by (eapply (acc_transport1 _ _ m m2); [exact ACC | exact MUm | lia | lia | exact SHL]);
    assert (BY2 : bytes_at bosegs m2 p d) by (first [exact BY | exact (bytes_at_transport bosegs [(sp - 176, sp)] m m2 _ _ BY MUm DJ)]);
    assert (MU2 : munch [(sp - 176, sp)] m0 m2) by (first [exact MU | exact (munch_trans _ _ _ _ MU MUm)]);
    assert (WM2 : wmono bosegs m0 m2) by (first [exact WM | eapply wmono_trans; [exact WM | assumption]])).
  clear ACC. try clear BY.
  assert (BY0 : bytes_at bosegs _ (p + 0) d) by (rewrite Z.add_0_r; exact BY2).
  pose proof BY2 as BY3. rewrite <- (firstn_skipn (q * 16) d) in BY3. apply bytes_at_app in BY3. destruct BY3 as [_ BY3].
  rewrite length_firstn in BY3.
  assert (LR : Z.of_nat (length (skipn (q * 16) d)) = n - 16 * Z.of_nat q) by (rewrite length_skipn; lia).
  replace (Z.of_nat (Init.Nat.min (q * 16) (length d))) with (16 * Z.of_nat q) in BY3 by lia.
  pose proof (acc_sub bosegs _ p n (p + 0) (16 * Z.of_nat q) ACC2 ltac:(lia) ltac:(lia)) as ACC1.
  pose proof (acc_sub bosegs _ p n (p + 16 * Z.of_nat q) (Z.of_nat (length (skipn (q * 16) d))) ACC2 ltac:(lia) ltac:(lia)) as ACC3.
  destruct (P.Zg_adler32_loops.adl_bnd (firstn (q * 16) d) a b (2^16) (2^16) 5552 ltac:(lia) ltac:(lia) ltac:(rewrite length_firstn; lia)) as [B1 B2].
  eapply evt_cut.
  { eapply evt_eq; [| eapply (az_do16A q d) with (p := p) (ofs := 0) (a := a) (b := b) (n := n); first [exact BY0 | exact ACC1 | eassumption | lia] ].
    zreg_eq. }
  intros ms' (x1' & x6'' & x8' & x9' & x10' & x11' & x12' & x13' & x16' & x18' & x19' & x20' & x21' & x22' & x23' & x28' & x29' & x30' & x31' & ->).
  rewrite (P.Zg_adler32.adl_raw_split (q * 16) d a b).
  eapply evt_eq; [| eapply (az_tailA (skipn (q * 16) d)) with (p := p) (k := 16 * Z.of_nat q) (n := n);
                    first [exact BY3 | exact ACC3 | exact MU2 | exact WM2 | eassumption | lia ] ].
  zreg_eq.
Qed.

Lemma adler32_z_gA : adler32_z_specA.
Proof.
  unfold adler32_z_specA. intros until m. intros ST LO LOS SPH HA HB HBL HL SEP BY ACC CC MI.
  destruct (Nat.eq_dec (length d) 1) as [L1|NL1].
  {
    destruct d as [|c [|]]; try discriminate L1. rewrite P.Zg_adler32.len1_spec_eq. cbn [length Z.of_nat Pos.of_succ_nat] in *.
    pose proof (bv_unsigned_in_range 8 c) as RC. change (bv_modulus 8) with 256 in RC.
    destruct (ACC 0 ltac:(lia)) as (b & SB & OK). rewrite Z.add_0_r in SB, OK.
    eapply evt_mono.
    { replace c with (Z_to_bv 8 (bv_unsigned c)) in BY
        by (apply bv_eq; rewrite Z_to_bv_unsigned; first [apply bv_wrap_small | symmetry; apply bv_wrap_small]; apply bv_unsigned_in_range).
      eapply (adler32_z_len1_specA sp lo adler B (bv_unsigned c) b); first [exact ST | exact BY | exact (conj (conj I I) SB) | exact OK | exact CC | exact MI | lia]. }
    intros ms' PO. unfold adler32_postA in PO.
    destruct PO as (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & ST').
    unfold adler32_postAS. exn_14. exists F, fc, m'. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI'| exact ST']. }
  assert (LEN1 : Z.of_nat (length d) <> 1) by lia. clear NL1.
  unfold ZA_ADLER32_Z. destruct CC as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp - 176, sp)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EB : bv_unsigned (wz B) = B) by (apply unsigned_lit; lia).
  assert (RA : 0 <= adler mod 65536 < 65536) by (apply Z.mod_pos_bound; lia).
  pose proof (P.Z_adler32.srliw16 adler HA) as ES.
  set (s2v := adler mod 2 ^ 32 / 2 ^ 16) in *.
  assert (RS2 : 0 <= s2v < 65536).
  { subst s2v. split; [apply Z.div_pos; [apply Z.mod_pos_bound|]; lia|]. apply Z.div_lt_upper_bound; [lia|]. pose proof (Z.mod_pos_bound adler (2^32)); lia. }
  rewrite (P.Zg_adler32.spec_gen adler B d LEN1) by lia. fold s2v.
  set (n := Z.of_nat (length d)) in *.

  assert (DJ : disjoint_from [(sp - 176, sp)] B n) by (cbn [disjoint_from]; split; [lia| exact I]).
  assert (SHL : shad (B + n) < sp - 176) by (unfold shad, SHB; lia).

  carve_frame 176%nat ST.
  apply (rw_cells_split_CB bosegs _ _ [] 176 _ [] [72; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep.

  zstep. lstep. lstep. clear G1. lstep.

  zstep. rewrite ES. do 3 zstep. zs. br_true. zs. br_false. zs.

  Ltac acc_now ACC MU SHL := with_mem ltac:(fun m1 => let H := fresh "ACC" in assert (H : acc bosegs m1 _ _)
    by (eapply (acc_transport1 _ _ _ m1); [exact ACC | exact MU | lia | lia | exact SHL])).
  zs. br_cases K16.
  2:{
      acc_now ACC MU SHL. eapply (az_shortA d); first [exact FR | exact ST | eassumption | exact MU | exact WM | lia]. }

  apply (rw_cells_split_CB bosegs _ _ [] 72 _ _ [32; 8; 24; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  do 3 zs. zs.
  zs. if_cases K347; br_norm K347; rewrite Z.shiftr_div_pow2 in K347 by lia; change (2 ^ 4) with 16 in K347.
  {
    zs. zs. acc_now ACC MU SHL. eapply (az_midA d); first [exact FR | exact ST | eassumption | exact MU | exact WM | lia]. }

  lazymatch type of FR with rw_cells _ _ _ (CB 32 ?j :: ?post) =>
    apply (rw_cells_split_CB bosegs _ _ [] 32 j post [8; 8; 8; 8]%nat) in FR; [| reflexivity]; cbn [mk_CB_cells app] in FR end.
  lazymatch type of FR with rw_cells _ _ _ (?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: CB 24 ?j :: ?post) =>
    apply (rw_cells_split_CB bosegs _ _ [c1; c2; c3; c4; c5] 24 j post [8; 8; 8]%nat) in FR; [| reflexivity]; cbn [mk_CB_cells app] in FR end.
  zs_to 0x951d0. acc_now ACC MU SHL.
  set (K := Z.to_nat (n / 5552)).
  assert (HKq : Z.of_nat K = n / 5552) by (subst K; rewrite Z2Nat.id; [reflexivity|]; apply Z.div_pos; lia).
  assert (HK2 : 5552 * Z.of_nat K <= n < 5552 * Z.of_nat K + 5552) by (rewrite HKq; lia).
  assert (HK1 : (1 <= K)%nat) by lia.
  assert (AB : ABASE = 65521) by reflexivity.
  assert (BY0 : bytes_at bosegs _ (B + 0) d) by (rewrite Z.add_0_r; eassumption).
  eapply evt_cut.
  { eapply evt_eq; [| eapply (az_nmaxA K d) with (B := B) (ofs := 0) (n := n) (a := adler mod 65536) (b := s2v);
      first [exact FR | exact ST | exact BY0 | rewrite Z.add_0_r; eassumption | eassumption | lia] ].
    zreg_eq. }
  clear FR ST BY0 MI.
  intros ms' (a' & b' & j40' & j48' & j56' & j64' & x1' & x8' & x9' & x10' & x13' & x16' & x18' & x19' & x20' & x21' & x22' & x23' & x24' & x27' & x29' & x30' & x31' & m' & E1 & E2 & R3 & R4 & -> & FR & ST & MI & MU' & WM' & BY' & ACC').
  rewrite !Z.add_0_r in BY', ACC'. rewrite !Z.add_0_l in *.
  lazymatch type of MU with munch _ m ?m1 =>
    pose proof (munch_trans _ m m1 m' MU MU') as MU2; pose proof (wmono_trans bosegs m m1 m' WM WM') as WM2 end.
  pose proof BY' as BYr. rewrite <- (firstn_skipn (K * NB) d) in BYr. apply bytes_at_app in BYr. destruct BYr as [_ BYr].
  rewrite length_firstn in BYr.
  assert (LR : Z.of_nat (length (skipn (K * NB) d)) = n - 5552 * Z.of_nat K) by (rewrite length_skipn; unfold NB; lia).
  pose proof (acc_sub bosegs m' B n (B + 5552 * Z.of_nat K) (Z.of_nat (length (skipn (K * NB) d))) ACC' ltac:(lia) ltac:(lia)) as ACCr.
  unfold PA_AZ_NXIT. zs. br_cases Kz.
  -
    rewrite firstn_all2 in E1, E2 by (unfold NB; lia).
    rewrite <- E1, <- E2. rewrite (Z.mod_small a' ABASE), (Z.mod_small b' ABASE) by lia.
    unfold PA_AZ_FIN.
    eapply az_finA; first [apply az_frameM_72; apply az_frameI_M; apply az_frameN_I; exact FR | exact ST | exact MI | exact MU2 | exact WM2 | lia].
  - replace (Z.of_nat (Init.Nat.min (K * NB) (length d))) with (5552 * Z.of_nat K) in BYr by (unfold NB in *; lia).
    rewrite (P.Zg_adler32.adl_raw_split (K * NB) d). rewrite <- (P.Zg_adler32.lor_congr (bZ (skipn (K * NB) d)) a' b' _ _ E1 E2).
    zs. zs. br_cases K16b.
    +
      assert (NE : skipn (K * NB) d <> []) by (intros E0; rewrite E0 in LR; cbn in LR; lia).
      unfold PA_AZ_BYTES0.
      eapply evt_eq; [| eapply (az_tail1A (skipn (K * NB) d)) with (p := B + 5552 * Z.of_nat K);
                        first [apply az_frameI_M; apply az_frameN_I; exact FR | exact ST | exact BYr | exact ACCr | exact NE | exact MI | exact MU2 | exact WM2 | lia] ].
      zreg_eq.
    +
      unfold PA_AZ_MID.
      eapply evt_eq; [| eapply (az_midA (skipn (K * NB) d)) with (p := B + 5552 * Z.of_nat K);
                        first [apply az_frameN_I; exact FR | exact ST | exact BYr | exact ACCr | exact MI | exact MU2 | exact WM2 | lia] ].
      zreg_eq.
Qed.

Local Lemma adler32_native : adler32_specA.
Proof.
  unfold adler32_specA. intros until m. intros ST LO LOS SPH HA HB HBL HL SEP BY ACC CC MI.
  unfold ZA_ADLER32. do 3 zstep. rewrite (Z.mod_small (Z.of_nat (length d)) 4294967296) by lia.
  eapply adler32_z_gA; eassumption.
Qed.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Adler.Entry.

Definition adler32_abi : @Checksum.Event.layout Z :=
  ltac:(Adler.Entry.shadow_layout bosegs 176 ZA_ADLER32 msteps stk bytes_at acc client_consts mem_inv
    ubsan_halts.Lib.FP.frm0 adler32_postAS (fun (post : mem -> machine_state -> Prop) (_ : bv 32) => post)).

Theorem adler32_verified : Adler.Spec.contract (Checksum.Event.image adler32_abi).
Proof. Adler.Entry.lift_shadow adler32_native mkFc. Qed.

Lemma adler32_gA : adler32_specA.
Proof. Adler.Entry.lower_shadow adler32_abi adler32_verified fc_ok. Qed.

