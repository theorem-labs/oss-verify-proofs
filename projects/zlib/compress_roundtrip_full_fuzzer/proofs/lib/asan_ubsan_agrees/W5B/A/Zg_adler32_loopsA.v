(* unit-d            B 1.4 (b5 red l.327): adler32_z's saved auipc base at 32(sp) is AZ_AUIPC = .rodata - 452 in the v6 asan-ubsan image (the auipc a3 at adler32_z+288; value moved by         per                   , the bundle numbers of this note removed); NEW az_red3 (as         's A copy) for 1.4's extra mod 2^64 after the sub; source md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_adler32_loopsA.v from live:BOBB/Zg_adler32_loopsA.v, source md5                                 , moved md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* reloc-p4gzb 1a606f21ddd545bd3fdf1e2788ee2e49 *)
(* [comment removed for export] *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZChecksum.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZChkArith.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZChkAdl.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.AdlerModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_adler32.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_adler32_loops.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zg_adler32_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zg_adler32_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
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

Definition PA_AZ_EPI : Z := (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x970)%Z).
Definition PA_AZ_FIN : Z := (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x968)%Z).
Definition PA_AZ_MOD : Z := (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x920)%Z).
Definition PA_AZ_TAIL : Z := (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x918)%Z).
Definition PA_AZ_TAIL1 : Z := (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x9ac)%Z).
Definition PA_AZ_BYTES0 : Z := (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x9b4)%Z).
Definition PA_AZ_BYTES : Z := 0x959b8.
Definition PA_AZ_DO16 : Z := (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x5c8)%Z).
Definition PA_AZ_DO16T : Z := (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x850)%Z).
Definition PA_AZ_IN16 : Z := (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x200)%Z).
Definition PA_AZ_IN16T : Z := (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x47c)%Z).
Definition PA_AZ_NBODY : Z := (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x168)%Z).
Definition AZ_TRAP : Z := (symaddr (Symbols.AsanUbsan.s_adler32_z + 0xa00)%Z).
Definition AZ_AUIPC : Z := 65820.

Lemma ltu_neg_false : forall p a, 0 <= a -> a + Z.pos p <= 2^64 -> bv_ltu (Z_to_bv 64 (Zneg p)) (Z_to_bv 64 a) = false.
Proof.
  intros p a Ha Hp. unfold bv_ltu. rewrite (Z_to_bv_eqm (Zneg p) (2^64 - Z.pos p)).
  2:{ rewrite <- (Z.mod_add (Zneg p) 1 (2^64)) by lia. f_equal. }
  rewrite !unsigned_lit by lia. apply Z.ltb_ge. lia.
Qed.
Lemma eqb_neg_false : forall p a, 0 <= a -> a + Z.pos p < 2^64 -> bv_eqb (Z_to_bv 64 a) (Z_to_bv 64 (Zneg p)) = false.
Proof.
  intros p a Ha Hp. unfold bv_eqb. rewrite (Z_to_bv_eqm (Zneg p) (2^64 - Z.pos p)).
  2:{ rewrite <- (Z.mod_add (Zneg p) 1 (2^64)) by lia. f_equal. }
  rewrite !unsigned_lit by lia. apply Z.eqb_neq. lia.
Qed.
Ltac gcond tac := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  replace c with false; [cbv iota| symmetry; tac; lia] end.
Ltac gE := zs; gcond ltac:(apply eqb_neg_false).
Ltac gN := zs; gcond ltac:(apply ltu_neg_false).

Lemma az_iblk16A : forall (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : byte) (rest : list byte)
    (sp' gp tp x7 x8 x9 x10 x12 x13 x14 x18 x19 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (B ofs a b c : Z),
  bytes_at bosegs m (B + ofs) (c0::c1::c2::c3::c4::c5::c6::c7::c8::c9::c10::c11::c12::c13::c14::c15::rest) ->
  acc bosegs m (B + ofs) 16 ->
  0 <= B + ofs -> B + ofs + 16 < 2^47 -> - 2^31 <= c < 2^31 - 1 -> mem_inv bosegs m ->
  let ab := adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b in
  evt bosegs (fun ms' => exists x7' x8' x9' x10' x12' x13' x14' x18' x19' x20' x21' x22' x23' x24' x27' x28' x29' x30' x31',
      ms' = MS (mkR (wz (c + 1)) sp' gp tp (wz SHB) (wz (ofs + 16)) x7' x8' x9' x10' (wz B) x12' x13' x14' (wz (snd ab))
                   (wz (SHB + (B + ofs) / 8 + 2)) (wz (fst ab)) x18' x19' x20' x21' x22' x23' x24' (wz (-16)) (wz (-17))
                   x27' x28' x29' x30' x31')
               F (wz PA_AZ_IN16T) fc None m (seg_rom bosegs))
    (MS (mkR (wz c) sp' gp tp (wz SHB) (wz ofs) x7 x8 x9 x10 (wz B) x12 x13 x14 (wz b) (wz (SHB + (B + ofs) / 8)) (wz a)
             x18 x19 x20 x21 x22 x23 x24 (wz (-16)) (wz (-17)) x27 x28 x29 x30 x31)
        F (wz PA_AZ_IN16) fc None m (seg_rom bosegs)).
Proof.
  intros until c; intros BY ACC Hp Hl Hc MI. cbv zeta. unfold PA_AZ_IN16, PA_AZ_IN16T, SHB in *.

  zs. zs. gE. do 13 (zs; gN). gN. gN.

  az_sh0 ACC (B + ofs) RS0 OK0 BB0.
  zs. clear RS0. rewrite (sxb_small _) by lia. join 12 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x284)%Z); [zs; sh_cases OK0; clear OK0 BB0|clear OK0 BB0].

  az_grp BY ACC (B + ofs) 1 7 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x29c)%Z). az_grp BY ACC (B + ofs) 2 28 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x2b4)%Z). az_grp BY ACC (B + ofs) 3 28 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x2cc)%Z).
  az_grp BY ACC (B + ofs) 4 29 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x2e4)%Z). az_grp BY ACC (B + ofs) 5 30 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x2fc)%Z). az_grp BY ACC (B + ofs) 6 31 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x314)%Z).
  az_grp BY ACC (B + ofs) 7 8 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x32c)%Z). az_grp BY ACC (B + ofs) 8 9 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x344)%Z). az_grp BY ACC (B + ofs) 9 18 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x35c)%Z).
  az_grp BY ACC (B + ofs) 10 19 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x374)%Z). az_grp BY ACC (B + ofs) 11 20 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x38c)%Z). az_grp BY ACC (B + ofs) 12 21 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x3a4)%Z).
  az_grp BY ACC (B + ofs) 13 22 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x3bc)%Z). az_grp BY ACC (B + ofs) 14 23 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x3d4)%Z). az_grp BY ACC (B + ofs) 15 14 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x3ec)%Z).

  az_rd BY (B + ofs) 15 RD15. zs. zs. clear RD15 BY ACC. zs_to (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x47c)%Z). rewrite (swrap32_cnt c) by lia. cbv beta.
  set_acc (fst (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b))
          (snd (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b)).
  apply evt_done. exn_19. zreg_eq.
Qed.

Lemma az_in16A : forall (j : nat) (d : list byte)
    (sp' gp tp x7 x8 x9 x10 x12 x13 x14 x18 x19 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (B ofs a b : Z),
  bytes_at bosegs m (B + ofs) d -> acc bosegs m (B + ofs) (16 * Z.of_nat j) ->
  (1 <= j <= 347)%nat -> 16 * Z.of_nat j <= Z.of_nat (length d) ->
  0 <= B + ofs -> B + ofs + Z.of_nat (length d) < 2^47 -> mem_inv bosegs m ->
  evt bosegs (fun ms' => exists x7' x8' x9' x10' x12' x13' x14' x18' x19' x20' x21' x22' x23' x24' x27' x28' x29' x30' x31',
      ms' = MS (mkR (wz 0) sp' gp tp (wz SHB) (wz (ofs + 16 * Z.of_nat j)) x7' x8' x9' x10' (wz B) x12' x13' x14'
                   (wz (snd (adl_raw (bZ (firstn (j * 16) d)) a b))) (wz (SHB + (B + ofs) / 8 + 2 * Z.of_nat j))
                   (wz (fst (adl_raw (bZ (firstn (j * 16) d)) a b)))
                   x18' x19' x20' x21' x22' x23' x24' (wz (-16)) (wz (-17)) x27' x28' x29' x30' x31')
               F (wz PA_AZ_NBODY) fc None m (seg_rom bosegs))
    (MS (mkR (wz (- Z.of_nat j)) sp' gp tp (wz SHB) (wz ofs) x7 x8 x9 x10 (wz B) x12 x13 x14 (wz b) (wz (SHB + (B + ofs) / 8)) (wz a)
             x18 x19 x20 x21 x22 x23 x24 (wz (-16)) (wz (-17)) x27 x28 x29 x30 x31)
        F (wz PA_AZ_IN16) fc None m (seg_rom bosegs)).
Proof.
  induction j as [|j IH]; intros until b; intros BY ACC Hj Hlo Hp Hl MI; [lia|].
  rewrite Nat2Z.inj_succ in *.
  do 16 (let c := fresh "c" in destruct d as [|c d]; [cbn [length] in Hlo; lia|]).
  cbn [length] in Hlo, Hl. rewrite !Nat2Z.inj_succ in Hlo, Hl.
  assert (BY' : bytes_at bosegs m (B + (ofs + 16)) d).
  { lazymatch type of BY with bytes_at _ _ _ (?a0::?a1::?a2::?a3::?a4::?a5::?a6::?a7::?a8::?a9::?a10::?a11::?a12::?a13::?a14::?a15::d) =>
      change (bytes_at bosegs m (B + ofs) ([a0;a1;a2;a3;a4;a5;a6;a7;a8;a9;a10;a11;a12;a13;a14;a15] ++ d)) in BY end.
    pose proof (proj2 (proj1 (bytes_at_app _ _ _ _ _) BY)) as H. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ] in H.
    replace (B + ofs + 16) with (B + (ofs + 16)) in H by lia. exact H. }
  pose proof (acc_sub bosegs m (B + ofs) _ (B + ofs) 16 ACC ltac:(lia) ltac:(lia)) as ACC1.
  pose proof (acc_sub bosegs m (B + ofs) _ (B + (ofs + 16)) (16 * Z.of_nat j) ACC ltac:(lia) ltac:(lia)) as ACC'.
  rewrite P.Zg_adler32_loops.firstn_blk, P.Zg_adler32_loops.bZ_app, adl_raw_app'.
  eapply evt_cut; [eapply az_iblk16A; [exact BY | exact ACC1 | lia | lia | lia | exact MI] |].
  intros ms' (x7' & x8' & x9' & x10' & x12' & x13' & x14' & x18' & x19' & x20' & x21' & x22' & x23' & x24' & x27' & x28' & x29' & x30' & x31' & ->).
  unfold PA_AZ_IN16T. zs. destruct (Nat.eq_dec j 0) as [->|NZ].
  - br_false. unfold PA_AZ_NBODY. zs. rewrite P.Zg_adler32_loops.firstn_blk0. cbn [bZ map adl_raw].
    apply evt_done. exn_19. zreg_eq.
  - br_true.
    with_regs ltac:(fun y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 =>
      lazymatch y17 with Z_to_bv _ ?A => lazymatch y15 with Z_to_bv _ ?Bv =>
        eapply evt_mono; [eapply evt_eq; [| eapply (IH d) with (ofs := ofs + 16) (a := A) (b := Bv);
                          [exact BY' | exact ACC' | lia | lia | lia | lia | exact MI]]; zreg_eq |] end end).
    intros ms' (x7'' & x8'' & x9'' & x10'' & x12'' & x13'' & x14'' & x18'' & x19'' & x20'' & x21'' & x22'' & x23'' & x24'' & x27'' & x28'' & x29'' & x30'' & x31'' & ->).
    exn_19. zreg_eq.
Qed.

Lemma az_blk16A : forall (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : byte) (rest : list byte)
    (x1 sp' gp tp x6 x8 x9 x10 x11 x12 x13 x16 x18 x19 x20 x21 x22 x23 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (p ofs a b n : Z),
  bytes_at bosegs m (p + ofs) (c0::c1::c2::c3::c4::c5::c6::c7::c8::c9::c10::c11::c12::c13::c14::c15::rest) ->
  acc bosegs m (p + ofs) 16 ->
  0 <= p + ofs -> p + ofs + 16 < 2^47 -> 16 <= n < 2^32 -> mem_inv bosegs m ->
  let ab := adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b in
  evt bosegs (fun ms' => exists x1' x6' x8' x9' x10' x12' x13' x16' x18' x19' x20' x21' x22' x28' x29' x30' x31',
      ms' = MS (mkR x1' sp' gp tp (wz SHB) x6' (wz p) x8' x9' x10' (wz (p + ofs)) x12' x13' (wz (ofs + 16))
                   (wz (snd ab)) x16' (wz (fst ab)) x18' x19' x20' x21' x22' (wz p) (wz (-17)) (wz (SHB + (p + ofs) / 8 + 2))
                   (wz (n - 16)) (wz 15) x28' x29' x30' x31')
               F (wz PA_AZ_DO16T) fc None m (seg_rom bosegs))
    (MS (mkR x1 sp' gp tp (wz SHB) x6 (wz p) x8 x9 x10 x11 x12 x13 (wz ofs) (wz b) x16 (wz a) x18 x19 x20 x21 x22 x23
             (wz (-17)) (wz (SHB + (p + ofs) / 8)) (wz n) (wz 15) x28 x29 x30 x31)
        F (wz PA_AZ_DO16) fc None m (seg_rom bosegs)).
Proof.
  intros until n; intros BY ACC Hp Hl Hn MI. cbv zeta. unfold PA_AZ_DO16, PA_AZ_DO16T, SHB in *.

  zs. zs. gE. do 14 (zs; gN). gN. zs.

  az_sh0 ACC (p + ofs) RS0 OK0 BB0.
  zs. clear RS0. rewrite (sxb_small _) by lia. join 12 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x654)%Z); [zs; sh_cases OK0; clear OK0 BB0|clear OK0 BB0].

  az_grp BY ACC (p + ofs) 1 16 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x66c)%Z). az_grp BY ACC (p + ofs) 2 6 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x684)%Z). az_grp BY ACC (p + ofs) 3 6 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x69c)%Z).
  az_grp BY ACC (p + ofs) 4 7 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x6b4)%Z). az_grp BY ACC (p + ofs) 5 28 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x6cc)%Z). az_grp BY ACC (p + ofs) 6 29 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x6e4)%Z).
  az_grp BY ACC (p + ofs) 7 30 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x6fc)%Z). az_grp BY ACC (p + ofs) 8 31 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x714)%Z). az_grp BY ACC (p + ofs) 9 8 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x72c)%Z).
  az_grp BY ACC (p + ofs) 10 9 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x744)%Z). az_grp BY ACC (p + ofs) 11 18 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x75c)%Z). az_grp BY ACC (p + ofs) 12 19 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x774)%Z).
  az_grp BY ACC (p + ofs) 13 20 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x78c)%Z). az_grp BY ACC (p + ofs) 14 21 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x7a4)%Z). az_grp BY ACC (p + ofs) 15 13 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x7bc)%Z).

  az_rd BY (p + ofs) 15 RD15. zs. zs. zs. clear RD15 BY ACC. zs_to (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x850)%Z). cbv beta.
  set_acc (fst (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b))
          (snd (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b)).
  apply evt_done. exn_17. zreg_eq.
Qed.

Lemma az_do16A : forall (q : nat) (d : list byte)
    (x1 sp' gp tp x6 x8 x9 x10 x11 x12 x13 x16 x18 x19 x20 x21 x22 x23 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (p ofs a b n : Z),
  bytes_at bosegs m (p + ofs) d -> acc bosegs m (p + ofs) (16 * Z.of_nat q) ->
  (1 <= q)%nat -> 16 * Z.of_nat q <= Z.of_nat (length d) -> 16 * Z.of_nat q <= n < 16 * Z.of_nat q + 16 -> n < 2^32 ->
  0 <= p + ofs -> p + ofs + Z.of_nat (length d) < 2^47 -> mem_inv bosegs m ->
  evt bosegs (fun ms' => exists x1' x6' x8' x9' x10' x11' x12' x13' x16' x18' x19' x20' x21' x22' x23' x28' x29' x30' x31',
      ms' = MS (mkR x1' sp' gp tp (wz SHB) x6' (wz p) x8' x9' x10' x11' x12' x13' (wz (ofs + 16 * Z.of_nat q))
                   (wz (snd (adl_raw (bZ (firstn (q * 16) d)) a b))) x16' (wz (fst (adl_raw (bZ (firstn (q * 16) d)) a b)))
                   x18' x19' x20' x21' x22' x23' (wz (-17)) (wz (SHB + (p + ofs) / 8 + 2 * Z.of_nat q))
                   (wz (n - 16 * Z.of_nat q)) (wz 15) x28' x29' x30' x31')
               F (wz PA_AZ_TAIL) fc None m (seg_rom bosegs))
    (MS (mkR x1 sp' gp tp (wz SHB) x6 (wz p) x8 x9 x10 x11 x12 x13 (wz ofs) (wz b) x16 (wz a) x18 x19 x20 x21 x22 x23
             (wz (-17)) (wz (SHB + (p + ofs) / 8)) (wz n) (wz 15) x28 x29 x30 x31)
        F (wz PA_AZ_DO16) fc None m (seg_rom bosegs)).
Proof.
  induction q as [|q IH]; intros until n; intros BY ACC Hq Hlo Hn Hn32 Hp Hl MI; [lia|].
  rewrite Nat2Z.inj_succ in *.
  do 16 (let c := fresh "c" in destruct d as [|c d]; [cbn [length] in Hlo; lia|]).
  cbn [length] in Hlo, Hl. rewrite !Nat2Z.inj_succ in Hlo, Hl.
  assert (BY' : bytes_at bosegs m (p + (ofs + 16)) d).
  { lazymatch type of BY with bytes_at _ _ _ (?a0::?a1::?a2::?a3::?a4::?a5::?a6::?a7::?a8::?a9::?a10::?a11::?a12::?a13::?a14::?a15::d) =>
      change (bytes_at bosegs m (p + ofs) ([a0;a1;a2;a3;a4;a5;a6;a7;a8;a9;a10;a11;a12;a13;a14;a15] ++ d)) in BY end.
    pose proof (proj2 (proj1 (bytes_at_app _ _ _ _ _) BY)) as H. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ] in H.
    replace (p + ofs + 16) with (p + (ofs + 16)) in H by lia. exact H. }
  pose proof (acc_sub bosegs m (p + ofs) _ (p + ofs) 16 ACC ltac:(lia) ltac:(lia)) as ACC1.
  pose proof (acc_sub bosegs m (p + ofs) _ (p + (ofs + 16)) (16 * Z.of_nat q) ACC ltac:(lia) ltac:(lia)) as ACC'.
  rewrite P.Zg_adler32_loops.firstn_blk, P.Zg_adler32_loops.bZ_app, adl_raw_app'.
  eapply evt_cut; [eapply az_blk16A; [exact BY | exact ACC1 | lia | lia | lia | exact MI] |].
  intros ms' (x1' & x6' & x8' & x9' & x10' & x12' & x13' & x16' & x18' & x19' & x20' & x21' & x22' & x28' & x29' & x30' & x31' & ->).
  unfold PA_AZ_DO16T. zs. destruct (Nat.eq_dec q 0) as [->|NZ].
  - br_false. unfold PA_AZ_TAIL. zs. rewrite P.Zg_adler32_loops.firstn_blk0. cbn [bZ map adl_raw].
    apply evt_done. exn_19. zreg_eq.
  - br_true.
    with_regs ltac:(fun y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 =>
      lazymatch y17 with Z_to_bv _ ?A => lazymatch y15 with Z_to_bv _ ?Bv =>
        eapply evt_mono; [eapply evt_eq; [| eapply (IH d) with (ofs := ofs + 16) (a := A) (b := Bv) (n := n - 16);
                          [exact BY' | exact ACC' | lia | lia | lia | lia | lia | lia | exact MI]]; zreg_eq |] end end).
    intros ms' (x1'' & x6'' & x8'' & x9'' & x10'' & x11'' & x12'' & x13'' & x16'' & x18'' & x19'' & x20'' & x21'' & x22'' & x23'' & x28'' & x29'' & x30'' & x31'' & ->).
    exn_19. zreg_eq.
Qed.

Lemma az_epiA : forall (sp v lo : Z) (j : list byte)
    (x1 gp tp x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 m : mem),
  rw_cells bosegs m (sp + -176) (CB 72 j :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk bosegs m lo (sp + -176) -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  mem_inv bosegs m -> munch [(sp - 176, sp)] m0 m -> wmono bosegs m0 m ->
  evt bosegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v lo m0)
    (MS (mkR x1 (wz (sp + -176)) gp tp x5 x6 x7 x8 x9 (wz v) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_EPI) fc None m (seg_rom bosegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH MI MU WM. unfold PA_AZ_EPI, adler32_postAS, ad_saved in *.
  pose proof ST as (STa & STb & _).
  assert (EU : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  do 13 zs. zs. release_frame FR ST sp. zs.
  apply evt_done. exn_16. exists m.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
Qed.

Lemma az_finA : forall (sp a b lo : Z) (j : list byte)
    (x1 gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 m : mem),
  rw_cells bosegs m (sp + -176) (CB 72 j :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk bosegs m lo (sp + -176) -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  0 <= a < 2^16 -> 0 <= b < 2^16 ->
  mem_inv bosegs m -> munch [(sp - 176, sp)] m0 m -> wmono bosegs m0 m ->
  evt bosegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z.lor (b * 2 ^ 16) a) lo m0)
    (MS (mkR x1 (wz (sp + -176)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (wz b) x16 (wz a) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_FIN) fc None m (seg_rom bosegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH Ha Hb MI MU WM. unfold PA_AZ_FIN.
  do 2 zs. rewrite P.Zg_adler32_loops.shl16_small by lia.
  eapply az_epiA; eassumption.
Qed.

Ltac az_magicA MI :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    let bs := eval vm_compute in (option.default [] (image_bytes bosegs (symaddr (Symbols.AsanUbsan.Sec.s_rodata + 0x30)%Z) 8)) in
    let RO := fresh "ROM" in
    assert (RO : ro_cells bosegs mm (symaddr (Symbols.AsanUbsan.Sec.s_rodata + 0x30)%Z) [CB (length bs) bs])
      by (apply ro_cells_image; [exact MI| vm_compute; reflexivity| lia| cbn; lia]);
    cbn [length] in RO end.

Definition az_frameM (j1 j2 : list byte) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  CB 32 j1 :: C8 (wz AZ_AUIPC) :: CB 32 j2 :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.
Definition az_frameT (j1 j2 : list byte) (n : Z) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  CB 32 j1 :: C8 (wz AZ_AUIPC) :: CB 24 j2 :: C8 (wz n) :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Lemma az_frameM_72 : forall (m : mem) A j1 j2 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra,
  rw_cells bosegs m A (az_frameM j1 j2 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells bosegs m A (CB 72 (j1 ++ cells_bytes [C8 (wz AZ_AUIPC)] ++ j2) :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
Proof.
  intros. pose proof (rw_cells_merge bosegs m A [] [CB 32 j1; C8 (wz AZ_AUIPC); CB 32 j2] (ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) H) as M.
  cbn [app cells_size cells_bytes csize cbytes Nat.add] in M. rewrite app_nil_r in M. exact M.
Qed.
Lemma az_frameT_M : forall (m : mem) A j1 j2 n s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra,
  rw_cells bosegs m A (az_frameT j1 j2 n s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells bosegs m A (az_frameM j1 (j2 ++ cells_bytes [C8 (wz n)]) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
Proof.
  intros. unfold az_frameT, az_frameM in *.
  pose proof (rw_cells_merge bosegs m A [CB 32 j1; C8 (wz AZ_AUIPC)] [CB 24 j2; C8 (wz n)] (ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) H) as M.
  cbn [app cells_size cells_bytes csize cbytes Nat.add] in M |- *. exact M.
Qed.

(* 1.4: `sub a2,a7,a1` is reduced mod 2^64 before the `srl`, so the step leaves one more mod than az_red1 has. *)
Lemma az_red3 : forall x, 0 <= x < RLIM ->
  x - (Z.shiftr ((Z.shiftr ((x - (P.Zg_adler32_loops.azq x) mod 18446744073709551616) mod 18446744073709551616) 1
                  + P.Zg_adler32_loops.azq x) mod 18446744073709551616) 15 * 65521) mod 18446744073709551616
  = x mod ABASE.
Proof.
  intros x Hx. pose proof (RQ_bound x Hx) as Q. unfold RQ, AMAGIC_IMAGE in Q.
  change (983265 * 4294967296 + 221234637) with 4223091239536077 in Q. fold (P.Zg_adler32_loops.azq x) in Q.
  rewrite (Z.mod_small (x - P.Zg_adler32_loops.azq x mod 18446744073709551616) 18446744073709551616).
  - apply P.Zg_adler32_loops.az_red1; exact Hx.
  - rewrite (Z.mod_small (P.Zg_adler32_loops.azq x) 18446744073709551616); unfold RLIM in *; lia.
Qed.

Lemma az_modA : forall (sp a b lo : Z) (j1 j2 : list byte)
    (x1 gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 m : mem),
  rw_cells bosegs m (sp + -176) (az_frameM j1 j2 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk bosegs m lo (sp + -176) -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  0 <= a < RLIM -> 0 <= b < RLIM ->
  mem_inv bosegs m -> munch [(sp - 176, sp)] m0 m -> wmono bosegs m0 m ->
  evt bosegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z.lor ((b mod ABASE) * 2 ^ 16) (a mod ABASE)) lo m0)
    (MS (mkR x1 (wz (sp + -176)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (wz b) x16 (wz a) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_MOD) fc None m (seg_rom bosegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH Ha Hb MI MU WM.
  unfold PA_AZ_MOD, RLIM, az_frameM, ad_saved, AZ_AUIPC in *. az_magicA MI.
  assert (EU : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  pose proof (RQ_bound a Ha) as Qa. pose proof (RQ_bound b Hb) as Qb.
  pose proof (RH_bound a Ha) as Ha2. pose proof (RH_bound b Hb) as Hb2.
  pose proof (RT_bound a Ha) as Ta. pose proof (RT_bound b Hb) as Tb.
  unfold RT, RH, RD, RQ, AMAGIC_IMAGE in Qa, Qb, Ha2, Hb2, Ta, Tb.
  change (988065 * 4294967296 + 221234637) with 4223091239536077 in *.
  zs. zs. do 16 zs. rewrite !Z.add_opp_r. fold (P.Zg_adler32_loops.azq a) (P.Zg_adler32_loops.azq b).
  rewrite ?az_red3, ?P.Zg_adler32_loops.az_red1, ?P.Zg_adler32_loops.az_red2 by (unfold RLIM; lia).
  pose proof (Z.mod_pos_bound a ABASE ltac:(unfold ABASE; lia)) as Ma. pose proof (Z.mod_pos_bound b ABASE ltac:(unfold ABASE; lia)) as Mb.
  unfold ABASE in Ma, Mb.
  eapply (az_finA sp); first [apply (az_frameM_72 m); exact FR | exact ST | exact MI | exact MU | exact WM | unfold ABASE; lia].
Qed.

Lemma az_bytesA : forall (d : list byte) (x1 sp' gp tp x8 x9 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (p a b : Z),
  bytes_at bosegs m p d -> acc bosegs m p (Z.of_nat (length d)) -> d <> [] -> 0 <= p -> p + Z.of_nat (length d) < 2^47 -> mem_inv bosegs m ->
  evt bosegs (fun ms' => exists x12' x13',
      ms' = MS (mkR x1 sp' gp tp (wz SHB) (wz 0) (wz (p + Z.of_nat (length d))) x8 x9 (wz (-1)) (wz (p + Z.of_nat (length d))) x12' x13' x14
                   (wz (snd (adl_raw (bZ d) a b))) x16 (wz (fst (adl_raw (bZ d) a b)))
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PA_AZ_MOD) fc None m (seg_rom bosegs))
    (MS (mkR x1 sp' gp tp (wz SHB) (wz (Z.of_nat (length d))) (wz p) x8 x9 (wz (-1)) (wz p) x12 x13 x14 (wz b) x16 (wz a)
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_BYTES) fc None m (seg_rom bosegs)).
Proof.
  induction d as [|c d IH]; intros until b; intros BY ACC NE Hp Hl MI; [congruence|].
  cbn [length] in Hl, ACC, BY |- *. rewrite Nat2Z.inj_succ in *. unfold SHB in *.
  pose proof (bv_unsigned_in_range 8 c) as RC. change (bv_modulus 8) with 256 in RC.
  assert (BY' : bytes_at bosegs m (p + 1) d).
  { change (c :: d) with ([c] ++ d) in BY. apply bytes_at_app in BY. exact (proj2 BY). }
  pose proof (acc_sub bosegs m p _ (p + 1) (Z.of_nat (length d)) ACC ltac:(lia) ltac:(lia)) as ACC'.
  unfold PA_AZ_BYTES. gE. az_sh1 ACC p RS OK BB.
  zs. zs. zs. clear RS. rewrite (sxb_small _) by lia. join 13 (symaddr (Symbols.AsanUbsan.s_adler32_z + 0x9d0)%Z); [zs; sh_cases OK; clear OK BB | clear OK BB ACC].
  az_rd BY p 0 Rd. zs. clear Rd BY. do 5 zs.
  try replace (wz (a + bv_unsigned c + b)) with (wz (b + (a + bv_unsigned c))) by (f_equal; lia).
  rewrite P.Zg_adler32_loops.bZ_cons, adl_raw_cons.
  destruct d as [|c2 d2].
  -
    cbn [length] in *. replace (Z.succ (Z.of_nat 0)) with 1 in * by reflexivity. zs. br_false. unfold PA_AZ_MOD. zs.
    apply evt_done. exn_2. cbn [bZ map adl_raw fst snd]. zreg_eq.
  - pose proof (Nat2Z.is_nonneg (length d2)) as L2. cbn [length] in *. rewrite !Nat2Z.inj_succ in *.
    zs. br_true.
    eapply evt_mono; [eapply evt_eq; [| eapply (IH x1 sp' gp tp) with (p := p + 1) (a := a + bv_unsigned c) (b := b + (a + bv_unsigned c)); [exact BY' | exact ACC' | discriminate | lia | lia | exact MI]]; zreg_eq |].
    intros ms' (x12' & x13' & ->). exn_2. zreg_eq.
Qed.

Lemma az_tail1A : forall (d : list byte) (sp a b p lo : Z) (j1 j2 : list byte)
    (x1 gp tp x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 m : mem),
  rw_cells bosegs m (sp + -176) (az_frameM j1 j2 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk bosegs m lo (sp + -176) -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  bytes_at bosegs m p d -> acc bosegs m p (Z.of_nat (length d)) -> d <> [] -> Z.of_nat (length d) <= 15 -> 0 <= p -> p + Z.of_nat (length d) < 2^47 ->
  0 <= a <= 2^32 -> 0 <= b <= 2^39 ->
  mem_inv bosegs m -> munch [(sp - 176, sp)] m0 m -> wmono bosegs m0 m ->
  evt bosegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               (Z.lor ((snd (adl_raw (bZ d) a b) mod ABASE) * 2 ^ 16) (fst (adl_raw (bZ d) a b) mod ABASE)) lo m0)
    (MS (mkR x1 (wz (sp + -176)) gp tp (wz SHB) (wz (Z.of_nat (length d))) (wz p) x8 x9 x10 x11 x12 x13 x14 (wz b) x16 (wz a)
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz PA_AZ_BYTES0) fc None m (seg_rom bosegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH BY ACC NE LE Hp Hl Ha Hb MI MU WM.
  destruct (P.Zg_adler32_loops.adl_bnd d a b (2^32) (2^39) 15 ltac:(lia) ltac:(lia) LE) as [B1 B2].
  unfold PA_AZ_BYTES0. zs. zs.
  eapply evt_cut.
  { eapply evt_eq; [| eapply (az_bytesA d); [exact BY | exact ACC | exact NE | lia | lia | exact MI]]. zreg_eq. }
  intros ms' (x12' & x13' & ->).
  eapply az_modA; first [exact FR | exact ST | exact MI | exact MU | exact WM | unfold RLIM; lia].
Qed.

Lemma az_tailA : forall (d : list byte) (sp a b p k n lo : Z) (j1 j2 : list byte)
    (x1 gp tp x6 x8 x9 x10 x11 x12 x13 x16 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 m : mem),
  rw_cells bosegs m (sp + -176) (az_frameT j1 j2 n s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk bosegs m lo (sp + -176) -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  bytes_at bosegs m (p + k) d -> acc bosegs m (p + k) (Z.of_nat (length d)) -> Z.of_nat (length d) <= 15 ->
  n = k + Z.of_nat (length d) -> 0 <= k -> 0 <= n < 2^32 -> 0 <= p -> p + n < 2^47 ->
  0 <= a <= 2^32 -> 0 <= b <= 2^39 ->
  mem_inv bosegs m -> munch [(sp - 176, sp)] m0 m -> wmono bosegs m0 m ->
  evt bosegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               (Z.lor ((snd (adl_raw (bZ d) a b) mod ABASE) * 2 ^ 16) (fst (adl_raw (bZ d) a b) mod ABASE)) lo m0)
    (MS (mkR x1 (wz (sp + -176)) gp tp (wz SHB) x6 (wz p) x8 x9 x10 x11 x12 x13 (wz k) (wz b) x16 (wz a)
             x18 x19 x20 x21 x22 x23 x24 x25 (wz (n - k)) x27 x28 x29 x30 x31)
        F (wz PA_AZ_TAIL) fc None m (seg_rom bosegs)).
Proof.
  intros until m. intros FR ST LO LOS SPH BY ACC LE Hn Hk Hn32 Hp Hl Ha Hb MI MU WM.
  unfold PA_AZ_TAIL. unfold az_frameT, ad_saved in FR.
  assert (EU : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  zs. destruct d as [|c d].
  - cbn [length Z.of_nat] in Hn. zs. br_false. cbn [bZ map adl_raw fst snd].
    eapply az_modA; first [apply (az_frameT_M m); exact FR | exact ST | exact MI | exact MU | exact WM | unfold RLIM; lia].
  - pose proof (Nat2Z.is_nonneg (length d)) as L2. cbn [length] in Hn, LE. rewrite ?Nat2Z.inj_succ in Hn, LE.
    zs. br_true. unfold PA_AZ_TAIL1. zs. zs.
    eapply evt_eq; [| eapply (az_tail1A (c :: d)) with (p := p + k);
      first [apply (az_frameT_M m); exact FR | exact ST | exact BY | exact ACC | discriminate | exact MI | exact MU | exact WM | cbn [length]; lia ] ].
    zreg_eq.
Qed.
